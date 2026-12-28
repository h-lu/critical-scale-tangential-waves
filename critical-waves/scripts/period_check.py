#!/usr/bin/env python3
"""Check the interval certificate in the appendix, using integer arithmetic.

Requires python-flint for multiplication of integer polynomials and matrices.
The data are inputs to a proof, not assumed bounds. No floating point linear
algebra or sampling is used. Printed, rounded diagnostics are informational.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
import hashlib
import json
from math import isqrt, lcm
from pathlib import Path
import sys
from flint import fmpz_poly, fmpz_mat

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
T = 9
DEN = 10**14
MOM = 10**44
SCALE = 10**12
EPS = Q(1, 10**8)         # claimed V+ enclosure on the half-line


def floor(x):
    return x.numerator//x.denominator


def up_sqrt(x):
    assert x >= 0
    if not x:
        return Q(0)
    return Q(1 + isqrt(floor(x*10**44)),10**22)


def atan_inv(n):
    a = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(50))
    return a, a + Q(1, 101*n**101)


a0,a1 = atan_inv(5)
b0,b1 = atan_inv(239)
PI2 = Q(floor((16*a0-4*b1)**2*10**57),10**57)
PI_ERR = Q(1,10**56)
assert 9 < PI2 < (16*a1-4*b0)**2 < PI2 + PI_ERR < 10


@cache
def moment(r, i):
    """Integral of s^(2r)*cos(i*pi*s) on [0,1], scaled by MOM.
    Error at most 2 units, by the two integrations by parts below.
    """
    assert 0 <= r <= 4
    i = abs(i)
    if not i:
        return MOM//(2*r+1)
    x = Q(0)
    e = Q(0)
    for j in range(1,r+1):
        a = 2*j*((-1)**i - (2*j-1)*x)
        e = (2*j*(2*j-1)*e/9 + abs(a)*PI_ERR/81)/(i*i)
        x = a/(i*i*PI2)
    assert e*MOM < 1
    return floor(x*MOM)


def mult(i):
    return 2 if i else 1


class Series:
    """Terms tau^p (s/T)^(2r) exp(i*m*pi*s/T+i*n*alpha).
    Store m,n >= 0. Coefficients are symmetric in each frequency.
    """
    def __init__(self, values, den=1):
        self.a = {k:v for k,v in values.items() if v}
        self.d = den
        self.ext = tuple(max((k[j] for k in self.a),default=0) for j in range(4))

    def __add__(self, z):
        den = lcm(self.d,z.d)
        a = {k:(den//self.d)*x for k,x in self.a.items()}
        for k,x in z.a.items():
            a[k] = a.get(k,0) + (den//z.d)*x
        return Series(a,den)

    def __sub__(self,z):
        return self + (-1)*z

    def __rmul__(self, q):
        return Series({k:q.numerator*x for k,x in self.a.items()}, self.d*q.denominator)

    def __mul__(self,z):
        # Kronecker substitution, with room for both negative frequencies.
        if not isinstance(z,Series):
            return z*self
        p,r,m,n = [a+b for a,b in zip(self.ext,z.ext)]
        def pos(i,j,k,l):
            return ((i*(r+1)+j)*(2*n+1)+l)*(2*m+1)+k
        def pack(y):
            P,R,M,N = y.ext
            v = [0]*(1+pos(P,R,2*M,2*N))
            for (i,j,k,l),b in y.a.items():
                for h in ({k,-k}):
                    for u in ({l,-l}):
                        v[pos(i,j,h+M,u+N)] = b
            return fmpz_poly(v)
        u = pack(self)*pack(z)
        return Series({(i,j,k,l):int(u[pos(i,j,k+m,l+n)])
                       for i in range(p+1) for j in range(r+1)
                       for l in range(n+1) for k in range(m+1)},self.d*z.d)

    def value(self,tau):
        a = defaultdict(int)
        e = self.ext[0]
        for (p,r,i,j),b in self.a.items():
            a[0,r,i,j] += b*tau.numerator**p*tau.denominator**(e-p)
        return Series(a,self.d*tau.denominator**e)

    def dz(self):
        """-d_alpha^2."""
        return Series({k:k[3]**2*b for k,b in self.a.items()},self.d)

    def ds(self):
        """-d_s^2 on trigonometric polynomials, pi error added separately."""
        assert not self.ext[1]
        return (PI2/T**2)*Series({k:k[2]**2*b for k,b in self.a.items()},self.d)

    def derivative(self, scale=1):
        return scale*Series({(p-1,r,i,j):p*b
                             for (p,r,i,j),b in self.a.items() if p},self.d)

    def sup(self):
        return Q(sum(mult(i)*mult(j)*abs(v)
                     for (p,r,i,j),v in self.a.items()),self.d)

    def norm(self):
        """Sum of L2 norms of the coefficients in tau, ds d(alpha)/pi."""
        rows = defaultdict(dict)
        for (p,r,i,j),b in self.a.items():
            rows[p,j,r][i] = b
        nr = self.ext[1]
        assert nr <= 2
        def dot(v,w,r):
            if not r:
                return sum(mult(i)*x*w.get(i,0) for i,x in v.items())*MOM
            # Add two units of moment error with the sign of the term.
            a = e = 0
            for i,x in v.items():
                for k,y in w.items():
                    z = x*y*mult(i)*mult(k)
                    a += z*(moment(r,abs(i-k))+moment(r,i+k))
                    e += 4*abs(z)
            return (a+e+1)//2
        totals = defaultdict(int)
        for (p,j,r),v in rows.items():
            for l in range(r+1):
                w = rows.get((p,j,l))
                if w:
                    totals[p] += mult(j)*mult(r-l)*dot(v,w,r+l)
        return sum(up_sqrt(Q(T*x,self.d**2*MOM)) for x in totals.values())

    def endpoint(self,normal=True):
        # Only used on pure trigonometric polynomials.
        assert not self.ext[1]
        a = defaultdict(int)
        for (p,r,i,j),x in self.a.items():
            if not normal:
                i,j = j,i
            a[p,j] += mult(i)*(-1)**i*x
        assert not any(a.values())


def read_series(row):
    assert all(type(v) is int for block in row for line in block for v in line)
    return Series({(p,0,i,j):v for p,block in enumerate(row)
                   for i,line in enumerate(block) for j,v in enumerate(line)},DEN)


def powers(*coeffs):
    return Series({(j,0,0,0):int(x) for j,x in enumerate(coeffs)})


def residual_norm(r,u):
    # The residual r uses PI2 and the approximate upper potential.
    # The normal bound covers both replacements.
    return r.norm()+2*EPS*u.norm()+3*PI_ERR*u.sup()*u.ext[2]**2


def upper_profile(row):
    d = read_series([[[i] for i in row]])
    d.endpoint()
    p = Series({(0,0,0,0):T,(0,1,0,0):T},2) + d
    assert Q(T,2)-d.sup() >= Q(4,5)
    r = d.ds()+p*p-Series({(0,0,0,0):1,(0,1,0,0):T**3},T)
    error = r.norm()+3*PI_ERR*d.sup()*d.ext[2]**2
    assert error <= EPS, float(error)
    print("upper potential: residual ~ %.4g" % float(error))
    return p

def projections(a, jmax):
    """Moments of a against cos(i*pi*s/T)*cos(j*alpha), normalized by T."""
    assert a.ext[0] == 0 and a.sup()<2000
    out = [[0]*(2*jmax+1) for _ in range(25)]
    for (p,r,i,j),x in a.a.items():
        if j>2*jmax:
            continue
        if not r:
            if i<=24:
                out[i][j] += 2*MOM*x
            continue
        for k in range(25):
            out[k][j] += x*mult(i)*(moment(r,abs(i-k))+moment(r,i+k))
    return [[v*SCALE//(2*MOM*a.d) for v in row] for row in out]


def compression(A,basis):
    def entry(i,j,k,l):
        return (A[abs(i-k)][abs(j-l)]+A[i+k][abs(j-l)]+
                A[abs(i-k)][j+l]+A[i+k][j+l])//4
    return [[entry(i,j,k,l) for k,l in basis] for i,j in basis]


def negative_pivots(H):
    """Symmetric elimination with downward rounding of each quotient.
    Return inertia for a matrix within n^2 integer units in operator norm.
    """
    n = len(H)
    neg = 0
    for i in range(n):
        v = H[i]
        assert v[i] != 0
        neg += int(v[i] < 0)
        for j in range(i+1,n):
            w = H[j]
            for k in range(j,n):
                w[k] -= v[j]*v[k]//v[i]
    return neg


def spectrum(upper,w,km,threshold,normal=False):
    """At most the returned number of eigenvalues <= threshold.
    The replacement error for V+ has already been added to threshold.
    """
    jmax = 0 if normal else floor(Q(9,2)/km)
    assert threshold < (4 if normal else Q(8,5))
    assert Q(81,4)+Q(8,5)-2*w.sup()-threshold >= 9
    assert (13**2*PI2 / T**2) > Q(81,4)
    c = 2*(upper-w)
    assert c.sup()<32
    basis = [(i,j) for j in range(jmax+1) for i in range(13)]
    n = len(basis)
    assert n <= 200
    B = compression(projections(c,jmax),basis)
    N = compression(projections(c*c,jmax),basis)
    inv = [mult(i)*mult(j) for i,j in basis]
    Y = fmpz_mat([[a*v for a,v in zip(row,inv)] for row in B])
    G = (Y*fmpz_mat(B)).tolist()
    H = [[x+(int(g)-y*SCALE)//(9*SCALE) for x,y,g in zip(a,b,z)]
         for a,b,z in zip(B,N,G)]
    for r,(i,j) in enumerate(basis):
        H[r][r] += floor(SCALE*(i*i*PI2/T**2+j*j*km**2-threshold)/inv[r])
        H[r][r] -= SCALE//10**6
    return negative_pivots(H),n


def small_chart(upper,row):
    x,y = map(read_series,row[:2])
    assert all(type(x) is int for x in row[2])
    lam = Q(1,DEN)*powers(*row[2])
    t = Q(1,10)*powers(1,1)
    assert all(j%2==0 for p,r,i,j in x.a)
    assert all(j%2==1 for p,r,i,j in y.a)
    x.endpoint()
    y.endpoint()
    x0,g = x.value(-1),y.value(-1)
    assert all(j==0 for p,r,i,j in x0.a)
    assert all(j==1 for p,r,i,j in g.a)
    assert x0.norm() - Q(1,10**22) > 2
    assert x0.sup() < Q(10,3)
    assert Q(99,100)+Q(1,10**22) < g.norm() < Q(101,100)
    assert (x-x0).sup() < Q(13,100)
    assert x.sup() < Q(17,5) and y.sup() < Q(181,100)
    assert x.dz().norm()<Q(8,100) and (y.dz()-g).norm()<Q(2,100)
    assert x.derivative(10).sup()<1 and y.derivative(10).sup()<1
    assert x.derivative(10).dz().norm()<1 and y.derivative(10).dz().norm()<1
    assert (lam-Q(537,200)*powers(1)).sup()<Q(13,200)
    assert (lam.derivative(10)+Q(3,4)*powers(1)).sup()<Q(1,4)
    assert (lam-lam.value(-1)).sup()<Q(13,100)
    assert (lam.value(-1)-Q(274,100)*powers(1)).sup()<Q(1,100)
    rhs1 = x.ds()+lam*x.dz()+2*upper*x-x*x-t*(y*y)
    rhs2 = y.ds()+lam*y.dz()+2*(upper-x)*y
    a = max(residual_norm(r,f) for r,f in ((rhs1,x),(rhs2,y)))
    b = max(residual_norm(r.derivative(10),f.derivative(10))
            for r,f in ((rhs1,x),(rhs2,y)))
    print('small: residual ~ %.4g, derivative ~ %.4g' % (float(a),float(b)))
    assert a < Q(1,10**6) and b < Q(1,10000)
    assert spectrum(upper,x0,0,Q(-28,10)+2*EPS,True)[0]==0
    assert spectrum(upper,x0,0,Q(34,10)+2*EPS,True)[0]<=1
    k=Q(162,100)
    assert (lam.value(Q(93,100))-k*k*powers(1)).a[0,0,0,0]>0
    assert (lam.value(Q(95,100))-k*k*powers(1)).a[0,0,0,0]<0
    for z in (Q(93,100),Q(95,100)):
        assert (lam.value(z)-k*k*powers(1)).sup()>Q(1,2000)
    z=Q(94,100)
    return x.value(z)+Q(44,100)*y.value(z)

def check(path):
    raw = Path(path).read_bytes()
    print("witness",hashlib.sha256(raw).hexdigest())
    rows = list(map(json.loads,raw.decode("ascii").splitlines()))
    assert len(rows)==26
    upper=upper_profile(rows[0][0])
    left=small_chart(upper,rows[1])
    end=1620
    worst=Q(0)
    largest=0
    print(" k-high k-low gap   dim   residual    drift      join (trial differences)")
    for ix,(hi,lo,row) in enumerate(rows[2:]):
        assert type(hi) is int and type(lo) is int and hi==end and 320<=lo<hi
        end=lo
        k=Q(1,2000)*powers(hi+lo,lo-hi)
        delta=Q([1,2,4,6][min(3,ix//4)],10)
        w=read_series(row)
        w.endpoint()
        c=w.value(0)
        drift=(w-c).sup()
        assert w.sup()<Q(11,2)
        # For a single pure trigonometric coefficient the only norm
        # error is rounding the square root up by <= 1e-22.
        assert c.norm()-Q(1,10**22)-(w-c).norm()>Q(1,2)
        jump=(w.value(-1)-left).sup()
        assert jump<(Q(1,200) if ix==0 else Q(1,1000)),float(jump)
        left=w.value(1)
        r=w.ds()+k*k*w.dz()+(2*upper-w)*w
        error=residual_norm(r,w)
        assert 400*error<delta**2
        worst=max(worst,400*error/delta**2)
        ne,n=spectrum(upper,c,Q(lo,1000),delta+2*drift+2*EPS)
        largest=max(largest,n)
        assert ne<=1
        print("%6d %5d %3.1f %5d %11.4g %9.5f %10.3g" %
              (hi,lo,float(delta),n,float(error),float(drift),float(jump)))
    assert end==320
    left.endpoint(normal=False)
    print("largest matrix",largest,"worst residual ratio %.6f"%float(worst))
    print("PASS: normal profile, small chart, 24 regular intervals, terminal traces")


if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else
          Path(__file__).resolve().parents[1]/"data"/"wave.txt")
