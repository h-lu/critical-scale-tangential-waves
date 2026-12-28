#!/usr/bin/env python3
"""Exact algebra behind the crest test. Requires SymPy. No ODE data."""
from itertools import product
from math import factorial
from sympy import (Matrix, Poly, Rational as Q, Symbol, binomial, diff, expand,
                   factor, prod, simplify, sqrt, symbols, zeros)


def equal(lhs, rhs):
    gap = simplify(lhs - rhs)
    if gap != 0:
        raise ArithmeticError("failed identity", gap)


def bernstein(expr, variables):
    polynomial = Poly(expr, *variables)
    degrees = polynomial.degree_list()
    values = []
    for alpha in product(*(range(k+1) for k in degrees)):
        coeff = sum(c * prod(binomial(i,j) / binomial(n,j)
                             for i,j,n in zip(alpha,beta,degrees))
                    for beta,c in polynomial.terms()
                    if all(i >= j for i,j in zip(alpha,beta)))
        values.append(coeff)
    return degrees, values


# Direct Taylor multiplication in the spatial variable s. Each moment is a
# signed derivative in sigma=s^2/2. No substitution of an unknown profile.
s,d = symbols("s d")


def jet(moments):
    return sum(m * (-s**2/2)**i / factorial(i) for i,m in enumerate(moments))


def moment(expr, i):
    return expand(expr).coeff(s,2*i) * (-2)**i * factorial(i)


def normal_potential():
    e = (Q(1,4)-d)/5
    j = (3*d/2-e)/7
    U = [Q(1,2), d, e, j, (2*e+3*d**2-j)/9]
    V = jet([1] + [-m for m in U])
    ode = diff(V,s,2) - V**2/2 + (3*d+Q(1,2))*s**2/2
    for i in range(5):
        equal(moment(ode,i), 0)
    det2 = Matrix(2,2,lambda i,j: U[i+j+1]).det()
    det3 = Matrix(3,3,lambda i,j: U[i+j]).det()
    equal(det2, (568*d**2+36*d-7)/2800)
    equal(det3, (173-392000*d**4-60032*d**3-5616*d**2-536*d)/1176000)
    if not (det2.subs(d,Q(1,12)) < 0 and det3.subs(d,Q(1,10)) < 0):
        raise ArithmeticError("determinant brackets")
    print("Potential jet residuals through order 4 vanish.")
    print("Hankel determinants", factor(det2), factor(det3))
    return V,e


def central():
    V,e = normal_potential()
    v,t,S,C,T3,r,J,R = symbols("v t S C T3 r J R")
    p,F = 1/v, v+1+t
    M = p*F
    D,u,G,E = 2*F-v, v**2/2, d*v**3, e*v**4
    f = jet([M*p**i*m for i,m in enumerate([1,1,r,J,R])])
    k = jet([M*p**(i+1)*m for i,m in enumerate([t,S,C,T3])])
    ode = diff(f,s,2) - V*f + f*f - k
    rec = [0, D+u-S-3*r, D*r+2*F+2*u+G-C-5*J,
           D*J+6*F*r+3*u*r+3*G+E-T3-7*R]
    for i,w in enumerate(rec):
        equal(moment(ode,i)/(M*p**(i+1)), w)
    print("Crest jet residuals agree through order 3.")
    B,A = Q(10,3),Q(13,6)
    Qf = R-2*B*J+(B**2+2*A)*r-2*B*A+A**2
    Qk = T3-3*C+Q(9,4)*S
    Qgk = J-C-Q(9,2)*(r-S)+Q(81,16)*(1-t)
    J0 = (D*r+2*F+2*u+Q(9,2)*(r-S)-Q(81,16)*(1-t))/6
    slope = (D+15)/7-2*B
    bound = ((D+15)*J0+6*F*r+3*u*r+v**4/20-3*(D*r+2*F+2*u)+Q(9,4)*S)/7
    bound = bound-2*B*J0+(B**2+2*A)*r-2*B*A+A**2
    # Exact decomposition into nonnegative terms modulo the two recurrences.
    equal(bound-Qf, (rec[3]-3*rec[2]+Qk+(v**4/20-E))/7
          - slope*(Qgk+G-rec[2])/6)
    z,y,w = symbols("z y w")
    tbox = 1-39*y/50
    cube = bound.subs(r,(D+u-S)/3).subs(
        {v:3*z/5,t:tbox,S:tbox+39*(1-y)*w/50}, simultaneous=True)
    degrees, coeffs = bernstein(cube,(z,y,w))
    equal(max(coeffs), -Q(1271,787500))
    if tuple(degrees) != (4,3,1) or len(coeffs) != 40:
        raise ArithmeticError("unexpected degrees")
    print("Cubic-domain polynomial",degrees,"coefficients",len(coeffs),
          "max",max(coeffs))
    p = Symbol("p",positive=True)
    cubic = p*(Q(19,24)-Q(43,50)*p+Q(7,25)*p**2)-Q(1,6)
    H = 1+2*p
    equal(cubic, p*(Q(9,8)+7*H*p/50-(H+p+1/(2*p))/3))
    bnd = [bernstein(cubic.subs(p,a+z/2),(z,))[1]
           for a in [Q(2,3),Q(7,6)]]
    print("Cubic coefficients",bnd)
    equal(min(map(min,bnd)),Q(37,2160))
    M = Q(13,3)
    gg = Symbol("G",positive=True)
    gaussian = Q(13,10)+2*M*(1-1/sqrt(1+gg/(5*M)))
    slope = diff(gaussian,gg).subs(gg,Q(65,9))
    intercept = (gaussian-slope*gg).subs(gg,Q(65,9))
    equal(slope,3*sqrt(3)/40)
    equal(intercept,Q(299,30)-39*sqrt(3)/8)
    if not (slope < Q(13,100) and intercept < Q(153,100)):
        raise ArithmeticError("affine Gaussian bound")
    print("Gaussian tangent",slope,intercept)


def derivative_tests():
    # Derivative with respect to s on the jet space, using f''=Vf-f^2+k.
    V,U,V2,f,fs,k,b,bs = symbols("V U V2 f fs k b bs")
    jetmap = {V:s*U, U:(V2-U)/s, f:fs, fs:V*f-f*f+k, k:-s*b*k, b:bs}
    def D(expr):
        return diff(expr,s)+sum(diff(expr,m)*m1 for m,m1 in jetmap.items())
    T = 3*f/4+s*fs-Q(1,4)
    minusAT = D(D(T)) - (V-2*f)*T
    Z = 2*V+s**2*U
    equal(minusAT, (Z-5*f/4)*f+11*k/4+s*D(k)+(V-2*f)/4)
    a,c = -fs/(s*f),k/f
    equal(k*D(T/k)/(s*f), V-f+c-7*a/4+b*(Q(3,4)-s**2*a-1/(4*f)))
    J = Z-5*f/4-Q(1,2)+V/(4*f)
    equal(k*D(minusAT/k)/(s*f), 3*U+V2+5*a*f/4+(U+V*a)/(4*f)
          +J*(b-a)-2*b*c-s*c*bs)
    print("Both quotient derivatives agree, including the discarded -s*c*b'.")


if __name__ == "__main__":
    central()
    derivative_tests()
