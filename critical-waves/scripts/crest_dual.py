#!/usr/bin/env python3
"""Separate rational check of the bounded part of the dilation test.

Two changes in the proof. Enclose b*c by linear combinations of two
majorants (dual inequalities, no minimizer selected), and use degree ten
for exp. Traverse the coordinates f, a, x with recursive calls. This
file uses no imports from the primary checker and reads no certificate.
"""
from fractions import Fraction
from functools import cache
from math import factorial

q = Fraction


@cache
def majorant(y):
    if y < 0 or 3*y >= 11:
        raise ValueError(y)
    return sum(y**j/factorial(j) for j in range(10)) + 3*y**10/(2*factorial(10))


def lower_bound(j, a, A, B, C, Y):
    """Minorants of J(b-a_actual) - 2*b*c. Works also if B < A."""
    if j < 0:
        return j*(B-a) + max(-2*Y, -2*B*C)
    # b>=a_actual and 0<c<=C. The first two bounds discard the J term.
    bounds = [-2*Y, -2*B*C]
    if j >= 2*C:
        # (j-2C)(b-a_actual) >= 0
        bounds.append(-2*C*A)
    else:
        # nonnegative multipliers of B-b and A-a_actual
        bounds.append((j-2*C)*B-j*A)
        # 2bc <= j*b + (2-j/C)*Y, by convex combination
        bounds.append(-j*A-(2-j/C)*Y)
    return max(bounds)


def sufficient(f, a, x, F, A, X):
    vlow = 1+(20-x)*x/80
    vhigh = 1+(32-X)*X/128
    if 3*vlow >= 2*F+3*X*A**2:
        return True
    # Upper envelope of M-1-p on [a,5/3] at the actual lower slope.
    C = max(F*majorant(X*A/2)-1-a, F*majorant(5*X/6)-q(8,3))
    C = min(C, A)
    if C <= 0 or vhigh + A + C < f + x*a*a:
        return True
    m = A*F*majorant(21*X/20)
    B = min(q(5,8)+m/2, q(153,100)+13*m/100,
            q(153,100)+q(13,100)*q(65,9))
    if B < a:
        return True
    P = 3*F - 4*F*x*a-1
    if P > 0 and 4*F*(vhigh-f) + B*P >= 3*F*a:
        return False

    Y = A*min(q(21,10), max(q(5,4),q(9,8)+7*m/50))
    if x:
        Y = min(Y,(vhigh+A+C-f)/x)
    u = (10-X)/20
    J4F = (8*F+1)*vlow+F*(4*x*u-5*F-2)
    D4F = (16-4*X/5)*F*u+5*f*F*a+u+vlow*a
    return D4F + 4*F*lower_bound(J4F/(4*F),a,A,B,C,Y) > 0


def split(lo, hi, depth=0):
    if sufficient(*lo,*hi):
        return 1, depth
    if depth >= 36:
        raise ValueError("exhausted",lo,hi)
    i = depth % 3
    lower, upper = lo.copy(),hi.copy()
    lower[i] = upper[i] = (lo[i]+hi[i])/2
    left,d1 = split(lo,upper,depth+1)
    right,d2 = split(lower,hi,depth+1)
    return left+right, max(d1,d2)


if __name__ == "__main__":
    n,depth = split([q(0)]*3,[q(13,3), q(5,3), q(3)])
    print(f"Dual inequalities: {n} rational leaves cover the box, depth {depth}.")
