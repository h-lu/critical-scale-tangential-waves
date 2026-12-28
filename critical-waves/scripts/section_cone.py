#!/usr/bin/env python3
"""Certificate for the normal sections. Uses integer and rational arithmetic.

No special functions, eigenvalue approximations or sampled solutions.
Each row covers a closed interval of Gaussian rates or the entire last ray.
Run with --write FILE to save the rational partition for separate checking.
"""
import argparse
import hashlib
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path

H = 96                         # elements per unit
N = 6*H
P = 10**6                      # mass and nodal coefficients
D = 10**22                     # exp enclosure
K = Q(21,10)
BETA = Q(6,5)
VSHIFT = Q(1,50)
BUP = Q(81,100)
END = 32
TAIL = Q(17,4)


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def root(x):
    """Outward sqrt with a rational mesh."""
    a = isqrt(floor(D*D*x))
    return Q(a,D), Q(a+1,D)


def decay(x):
    """Lower and upper bound times D for exp(-x), x >= 0."""
    assert 0 <= x <= 1000
    m = 2**24
    a = floor(D*(1-x/m))
    b = ceil(D/(1+x/m))
    for _ in range(24):
        a = a*a//D
        b = (b*b+D-1)//D
    return a,b


def samples(t, upper):
    """Enclose exp(-t*j*j/(2H*H)) times D, j=0,...,N."""
    r = decay(t/(2*H*H))[upper]
    y = D
    extra = D-1 if upper else 0
    c = (r*r+extra)//D
    out = [y]
    for _ in range(N):
        y = (y*r+extra)//D
        r = (r*c+extra)//D
        out.append(y)
    return out


def hat_data():
    low = samples(BETA, False)
    high = samples(BETA, True)
    E = [P*v//D for v in low]
    E[-1] = 0
    assert all(b*P <= (e+2)*D for b,e in zip(high,E))
    r = []
    for j in range(N+1):
        r.append((E[j-1]+2*E[j] if j else 0)
                 + (2*E[j]+E[j+1] if j<N else 0))
    return r


def base_lower(j):
    x = Q(j*j,H*H)
    return floor(P*max(1+x/4-x*x/80,root(3*x/4)[0]))


R = hat_data()
V = [base_lower(j) for j in range(N+1)]


def exponential_part(t):
    v = 4*(Q(7,20)-t)
    a,b = decay(6*t)
    return min(v*a,v*b)/D, max(v*a,v*b)/D


@lru_cache(None)
def endpoint(t):
    c = Q(5,11)
    a,b = root(1+t*Q(10,9))
    return c/b,c/a,exponential_part(t)


def rho(lo, hi):
    # The last term has its minimum at 7/20+1/6.
    A,B,Ea = endpoint(lo)
    U,V_,Eb = endpoint(hi)
    C = [Ea,Eb]
    turn = Q(31,60)
    if lo < turn < hi:
        C.append(endpoint(turn)[2])
    return (U+(lo-Q(11,5))/125+min(x[0] for x in C),
            B+(hi-Q(11,5))/125+max(x[1] for x in C))


def choice(lo, hi):
    if hi is None:
        # rho >= (32-11/5)/125 - 4*32*exp(-192) on the ray
        assert (32-Q(11,5))/125+endpoint(Q(32))[2][0] >= 1/TAIL
        return TAIL,Q(3,2)
    a,b = rho(lo,hi)
    if a <= Q(1,6):
        return None
    amplitude = Q(ceil(P/a),P)
    abar = 1+BETA/2+1/(8*BETA) - 2*root(2*BETA/(2*BETA+hi))[0]/b
    needed = (K*K+abar)/(2*K)
    trial = min(Q(3,4), Q(3,5)*lo-Q(1,10))
    gamma = Q(ceil(2000*max(needed+Q(1,200), trial, Q(1,20))),2000)
    assert Q(1,20) <= gamma <= Q(3,2)
    return amplitude,gamma


def inertia(pot, gamma):
    """Sylvester inertia of the tridiagonal matrix with one border.

    Multiply the whole matrix by 6*H*P. D_j is a tridiagonal determinant,
    F_j the bordered determinant and R_j the last adjugate pairing.
    Border diagonal is rounded down, giving a lower rank penalty after
    taking the Schur complement.
    """
    c0 = 6*H*H*P
    f = -ceil(6*H*P*BUP/(gamma+K)**2)
    d, dp, fp, r = 1,0,0,0
    changes = 0
    for j,b in enumerate(R):
        a = c = 0
        if j:
            a = c0+2*pot[j-1]
            c = pot[j-1]-c0
        if j<N:
            a += c0+2*pot[j]
        new = a*d-c*c*dp
        if new == 0:
            return False
        changes += (new<0) != (d<0)
        if changes > 1:
            return False
        f,fp = a*f-c*c*fp-b*b*d+2*b*c*r,f
        r = b*d-c*r
        d,dp = new,d
    return f<0 and changes<=1


def attempt(lo, hi):
    out = choice(lo,hi)
    if out is None:
        return None
    amplitude,gamma = out
    assert 0 < amplitude <= 6
    top = samples(lo,True)
    mul,den = (2*P*amplitude).as_integer_ratio()
    offset = ceil(P*(gamma**2+VSHIFT))
    md = D*den
    pot = [v-offset-(mul*y+md-1)//md for v,y in zip(V,top)]
    if pot[-1] <= 0:
        return None
    assert min(pot)>=-14*P and max(pot)<=6*P
    return out if inertia(pot,gamma) else None


def partition():
    rows = []
    def rec(lo, hi, depth):
        out = attempt(lo,hi)
        if out is not None:
            rows.append((lo,hi,*out,depth))
            return
        if depth >= 20:
            raise ArithmeticError("uncertified subinterval "+str((lo,hi)))
        mid = (lo+hi)/2
        rec(lo,mid,depth+1)
        rec(mid,hi,depth+1)
    rec(Q(0),Q(END),0)
    last = attempt(Q(END),None)
    if last is None:
        raise ArithmeticError("unverified ray")
    rows.append((Q(END),"inf",*last,0))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",type=Path)
    ap.add_argument("--compare",type=Path)
    args = ap.parse_args()
    rows = partition()
    data = "left\tright\tamplitude_upper\tgamma\tdepth\n"
    data += "".join("\t".join(map(str,r))+"\n" for r in rows)
    data = data.encode("ascii")
    print("elements",N,"rate intervals",len(rows)-1,
          "max_depth",max(r[-1] for r in rows))
    print("tail",rows[-1][0],rows[-1][1],rows[-1][2],rows[-1][3])
    print("partition SHA256",hashlib.sha256(data).hexdigest())
    if args.compare and args.compare.read_bytes()!=data:
        raise ArithmeticError("partition file differs")
    if args.write:
        args.write.write_bytes(data)


if __name__=="__main__":
    main()
