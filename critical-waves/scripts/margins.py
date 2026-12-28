#!/usr/bin/env python3
"""Test the strict rational margins in Appendix C.1 without matrix elimination."""
from fractions import Fraction as Q

from inputs import waves
import period_check as pc


def upper_profile(vector):
    d = pc.read_series([[[v] for v in vector]])
    length = pc.T
    p = pc.Series({(0, 0, 0, 0): length, (0, 1, 0, 0): length}, 2) + d
    assert Q(length, 2) - d.sup() >= Q(4, 5)
    known = pc.Series({(0, 0, 0, 0): 1, (0, 1, 0, 0): length**3}, length)
    residual = d.ds() + p*p - known
    bound = residual.norm() + 3 * pc.PI_ERR * d.sup() * d.ext[2]**2
    assert bound < Q(1237, 10**13) < pc.EPS
    print("Upper profile: residual < 1.237e-10 < 1e-8")
    return p


def small_profile(upper, row):
    x, y = map(pc.read_series, row[:2])
    lam = Q(1, pc.DEN) * pc.powers(*row[2])
    t = Q(1, 10) * pc.powers(1, 1)
    first = x.ds() + lam*x.dz() + 2*upper*x - x*x - t*(y*y)
    second = y.ds() + lam*y.dz() + 2*(upper-x)*y
    for residual, factor in ((first, x), (second, y)):
        assert pc.residual_norm(residual, factor) < Q(6, 10**8)
        differentiated = pc.residual_norm(residual.derivative(10), factor.derivative(10))
        assert differentiated < Q(8, 10**8)
    print("Small amplitude: residual < 6e-8, derivative < 8e-8")


def regular_profiles(upper, rows):
    for index, (hi, lo, coefficients) in enumerate(rows):
        k = Q(1, 2000) * pc.powers(hi + lo, lo - hi)
        delta = Q((1, 2, 4, 6)[min(index // 4, 3)], 10)
        u = pc.read_series(coefficients)
        residual = u.ds() + k*k*u.dz() + (2*upper-u)*u
        assert 400 * pc.residual_norm(residual, u) < Q(643, 1000) * delta**2
    print("All 24 intervals: 400 r / delta^2 < 643/1000")


if __name__ == "__main__":
    data = waves()
    potential = upper_profile(data[0][0])
    small_profile(potential, data[1])
    regular_profiles(potential, data[2:])
