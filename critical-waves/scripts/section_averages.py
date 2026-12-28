#!/usr/bin/env python3
"""Second section test by cell averages, without importing section_cone.

Use the proposed partition and gamma from the TSV, re-checking both
inequalities. Gaussian amplitudes are re-enclosed on each interval.
All enclosures and the LDL^T elimination below use integer arithmetic.
See Verification.tex for the passage from functions to the matrix.
"""
import csv
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache

DEN = 10**45
J = 180
L = 7*J
K = F(21,10)
DAMP = F(999,1000)
MARGIN = F(1,500)
ROOT = Path(__file__).resolve().parent.parent


def down(x):
    return (x*DEN).__floor__()


def up(x):
    return (x*DEN).__ceil__()


def check(cond):
    if not cond:
        raise ValueError("incomplete certificate")


@lru_cache(None)
def sqrt_bounds(x):
    check(isinstance(x, F) and 0 <= x < 1024)
    a,b = 0,32*DEN
    while b-a>1:
        c = (a+b)//2
        if c*c*x.denominator <= DEN*DEN*x.numerator:
            a = c
        else:
            b = c
    return F(a,DEN),F(b,DEN)


@lru_cache(None)
def exp_bounds(x):
    """Alternating Taylor polynomials on [0,1], then ten squarings."""
    check(isinstance(x,F) and 0 <= x <= 1024)
    # Horner sums over outward fixed point intervals
    a,b = DEN,DEN
    u,v = x.numerator,x.denominator*1024
    for n in range(24,0,-1):
        a,b = DEN-(b*u+n*v-1)//(n*v), DEN-(a*u)//(n*v)
    # Even order is an upper bound. 1/25! < 10^-25.
    a -= DEN//10**25
    check(a>0)
    for _ in range(10):
        a,b = a*a//DEN, (b*b+DEN-1)//DEN
    return F(a,DEN),F(b,DEN)


def density_bounds(x,y):
    def last(t):
        v = 4*(F(7,20)-t)
        a,b = exp_bounds(6*t)
        return min(v*a,v*b),max(v*a,v*b)

    def pair(a,b):
        # Use only a monotone lower/upper bound for each addend.
        s = sqrt_bounds(1+a*F(10,9))[0]
        t = sqrt_bounds(1+b*F(10,9))[1]
        tmin = min(b,max(F(31,60),a))
        return (F(5,11)/t+(a-F(11,5))/125+last(tmin)[0],
                F(5,11)/s+(b-F(11,5))/125+max(last(a)[1],last(b)[1]))

    v = [pair(x+(y-x)*i/8,x+(y-x)*(i+1)/8) for i in range(8)]
    return min(a for a,b in v),max(b for a,b in v)


def rayleigh(x, y, gamma):
    B = F(409,240)
    if y is None:
        check(x==32)
        # t exp(-6t) decreases. 128 exp(-192) < 128 / 2^192.
        amp = F(1,1)/((32-F(11,5))/125-F(128,2**192))
        val = B
    else:
        a,b = density_bounds(x,y)
        check(a>0)
        amp = 1/a
        val = B-2*sqrt_bounds(F(12,5)/(F(12,5)+y))[0]/b
    check(F(1,20)<=gamma<=F(3,2) and amp<6)
    check(2*K*gamma-K*K-val>F(1,100))
    return amp


def iv(x):
    return down(x), up(x)


def subtract(x,y):
    return x[0]-y[1],x[1]-y[0]


def prod(x,y):
    a,b = x
    c,d = y
    v = a*c,a*d,b*c,b*d
    return min(v)//DEN, -(-max(v)//DEN)


def inv(x):
    a,b = x
    check(a*b>0)
    return DEN**2//b,-(-DEN**2//a)


def check_matrix(v,gamma):
    """Eliminate the scalar chain starting at its outer end."""
    c = -DAMP*J
    ci, c2 = iv(c),iv(c*c)
    diag = iv(-F(81,100)/(K+gamma)**2)
    left = (0,0)
    edge = (0,0)
    negative = 0
    for j in range(L-1,-1,-1):
        a = iv(-c*(1 if j in (0,L-1) else 2)+v[j]/J)
        aa = subtract(a,left)
        negative += aa[1]<0
        ai = inv(aa)
        b = subtract(WEIGHTS[j],edge)
        bi = prod(b,ai)
        left,edge = prod(c2,ai),prod(ci,bi)
        diag = subtract(diag,prod(b,bi))
    check(diag[0]*diag[1]>0)
    negative += diag[1]<0
    check(negative==1)


def potential(j):
    s = F(j,J)
    x = s*s
    return max(1+x/4-x*x/80,s*sqrt_bounds(F(3,4))[0])


def midweight(j):
    s = F(2*j+1,2*J)
    a,b = exp_bounds(F(3,5)*s*s)
    check(b-a < F(1,10**8))
    return iv(a/J)


WEIGHTS = [midweight(j) for j in range(L)]
BASE = [potential(j) for j in range(L+1)]


def main():
    with (ROOT/"data"/"section-cone.tsv").open("r",encoding="ascii") as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    prev=F(0)
    for row in rows:
        x = F(row["left"])
        y = None if row["right"]=="inf" else F(row["right"])
        check(prev==x and (y is None or x<y))
        gamma = F(row["gamma"])
        amplitude = rayleigh(x,y,gamma)
        check(amplitude<=F(row["amplitude_upper"]))
        v = []
        for j,a in enumerate(BASE):
            _,b = exp_bounds(x*F(j*j,2*J*J))
            low = a-gamma**2-2*amplitude*b
            check(low>-14)
            v.append(low-MARGIN)
        check(v.pop()>0)
        check_matrix(v,gamma)
        prev=y
    check(prev is None)
    print("second test: averages on",L,"cells, interval LDL, left from the last cell")
    print("continuous Gaussian rates from zero to infinity:", len(rows),"intervals")
    print("first inequality margin > 1/100, second lower bound certified")


if __name__=="__main__":
    main()
