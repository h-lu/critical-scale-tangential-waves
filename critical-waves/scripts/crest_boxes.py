#!/usr/bin/env python3
"""Rational bisection proof for the two crest inequalities in the paper.

No numerical profile or floating-point operation is used. Only standard
Python modules are needed. Inputs and the order of bisection are fixed.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache


@lru_cache(maxsize=4096)
def exp_upper(t):
    """Sum through degree 11 plus 4/3 times the term of degree 12."""
    if not 0 <= t <= Q(63, 20):
        raise ArithmeticError("outside the Taylor bound")
    result = Q(4, 3)
    for k in range(12, 0, -1):
        result = 1 + (t / k) * result
    return result


def certify(box):
    """Return a reason if this box has been proved, else None."""
    (x, X), (a, A), (f, F) = box
    v = 1 + x/4 - x*x/80
    V = 1 + X/4 - X*X/128
    u = (1 - X/10)/2
    if X*A*A + 2*F/3 < v:
        return "energy"

    C = min(A, max(F*exp_upper(A*X/2) - 1 - a,
                   F*exp_upper(5*X/6) - Q(8, 3)))
    if C < max(0, f - V + x*a*a - A):
        return "curvature"

    G = min(Q(65, 9), A*F*exp_upper(21*X/20))
    B = min((153 + 13*G)/100, Q(5, 8) + G/2)
    H = min(Q(21, 10), max(Q(5, 4), Q(9, 8) + 7*G/50))
    Y = A*H
    if x > 0:
        Y = min(Y, (V + A + C - f)/x)

    P = Q(3, 4) - x*a - 1/(4*F)
    if P > 0 and V - f - 3*a/4 + P*B >= 0:
        return None

    J = 2*v + x*u - 5*F/4 - Q(1, 2) + v/(4*F)
    D = (4 - X/5)*u + 5*f*a/4 + (u + v*a)/(4*F)
    if J < 0:
        D += J*(B-a) - 2*min(Y, C*B)
    elif J >= 2*C:
        D -= 2*min(Y, C*A)
    else:
        b = max(A, min(B, Y/C))
        D += J*(b-A) - 2*min(Y, C*b)
    return "signs" if D > 0 else None


def run():
    start = ((Q(0), Q(3)), (Q(0), Q(5, 3)), (Q(0), Q(13, 3)))
    stack = [(start, 0)]
    counts = Counter()
    depth = 0
    total = 0
    while stack:
        box, level = stack.pop()
        total += 1
        depth = max(level, depth)
        reason = certify(box)
        if reason is not None:
            counts[reason] += 1
            continue
        if level >= 30:
            raise ArithmeticError("unproved box", box)
        axis = level % 3
        lo, hi = box[axis]
        mid = (lo + hi) / 2
        for side in ((lo, mid), (mid, hi)):
            new = box[:axis] + (side,) + box[axis+1:]
            stack.append((new, level + 1))
    leaves = sum(counts.values())
    if 2*leaves - 1 != total:
        raise ArithmeticError("incomplete binary tree")
    print("Every leaf certified by rational inequalities.")
    print(f"Visited {total} boxes with {leaves} leaves at depth at most {depth}.")
    for reason in sorted(counts):
        print(reason, counts[reason])


if __name__ == "__main__":
    run()
