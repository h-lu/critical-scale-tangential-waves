#!/usr/bin/env python3
"""Independent check of the continuum of periods.

Uses Arb balls, cosine products, an alternate high-mode bound, a different
Galerkin subspace and an interval test after congruence. The only shared
input with period_check.py is the integer witness. Approximate eigenvectors
are arbitrary trial columns. They need not enclose the true eigenvectors.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"

from collections import defaultdict
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
import numpy as np
from scipy.linalg import eigh
from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
ctx.prec=168
PI=arb.pi()
LET=arb("1e-8")
ONE=arb(1)
D=10**14


@cache
def mu(n,r):
    """Mean of x^(2r) cos(n*pi*x) on [0,1]."""
    if n==0:
        return ONE/(2*r+1)
    if r==0:
        return arb(0)
    y=1/(n*PI)**2
    z=0
    a=1
    for m in range(2*r,0,-2):
        a*=m*(m-1)
        # (-1)^(r-m/2) (2r)!/(m-1)! y^(r+1-m/2)
        z+=(-1)**(r-m//2)*(a//(m-1))*y**(r+1-m//2)
    return z*(-1)**n


def integrate(row,mid,r,i=0):
    if r==0:
        return (row[mid+i]+(row[mid-i] if mid>=i else arb(0)))/2
    return sum((mu(abs(m-mid+i),r)+mu(abs(m-mid-i),r))*z
               for m,z in enumerate(row.coeffs()))/2


class P:
    # Sum of a * t^p * (s/9)^(2*r) * cos(n alpha).
    # Each a is a shifted Laurent polynomial in exp(i*pi*s/9).
    def __init__(self,shift,terms):
        self.shift=shift
        self.rows=terms

    def __add__(self,y):
        if not isinstance(y,P):
            y=constant(y)
        k=max(self.shift,y.shift)
        res=defaultdict(arb_poly)
        for v in (self,y):
            for key,a in v.rows.items():
                res[key]+=a.left_shift(k-v.shift)
        return P(k,res)

    def __sub__(self,y):
        return self+y*(-1)

    def __mul__(self,y):
        if not isinstance(y,P):
            return P(self.shift,{k:a*y for k,a in self.rows.items()})
        res=defaultdict(arb_poly)
        for (p,r,n),a in self.rows.items():
            for (q,s,m),b in y.rows.items():
                t=a*b*arb(".5")
                res[p+q,r+s,m+n]+=t
                res[p+q,r+s,abs(m-n)]+=t
        return P(self.shift+y.shift,res)

    def at(self,x):
        res=defaultdict(arb_poly)
        for (p,r,n),a in self.rows.items():
            res[0,r,n]+=a*(x**p)
        return P(self.shift,res)

    def dt(self):
        return P(self.shift,{(p-1,r,n):a*(10*p) for (p,r,n),a in self.rows.items() if p})

    def lap(self,normal=False):
        res={}
        for k,a in self.rows.items():
            assert not k[1]
            if normal:
                res[k]=arb_poly([v*((h-self.shift)*PI/9)**2 for h,v in enumerate(a.coeffs())])
            else:
                res[k]=a*k[2]**2
        return P(self.shift,res)

    def upper(self):
        return sum(abs(z) for a in self.rows.values() for z in a.coeffs())

    def num(self):
        # Orthogonality in the angular variable. Integrate the square
        # of each coefficient of the parameter separately.
        b=defaultdict(list)
        for (p,r,j),a in self.rows.items():
            b[p,j].append((r,a))
        squares=defaultdict(arb)
        for (p,j),row in b.items():
            for i,(r,a) in enumerate(row):
                for s,c in row[:i+1]:
                    squares[p]+=integrate(a*c,2*self.shift,r+s)*(1 if r==s else 2)/(1+(j>0))
        # For a single parameter coefficient this exceeds its norm
        # by at most 3e-18 (before ball rounding).
        return sum(3*(x+arb("1e-36")).sqrt() for x in squares.values())

    def number(self):
        assert all(k==(0,0,0) for k in self.rows) and self.shift==0
        return self.rows[0,0,0][0]

    def moment(self,i,j):
        return sum(integrate(a,self.shift,r,i) for (_,r,n),a in self.rows.items()
                   if n==j)/(1+(j>0))


def constant(ascalar):
    return P(0,{(0,0,0):arb_poly([ascalar])})


def linear(a,b):
    return P(0,{(0,0,0):arb_poly([a]),(1,0,0):arb_poly([b])})


def input_series(row,parity=-1,terminal=False):
    # Check compact extensions and the special harmonics at t=0 on integers.
    b=np.asarray(row,dtype=object)
    assert b.ndim==3 and all(type(v) is int for v in b.flat)
    d,i,n=b.shape
    assert all(x==0 for x in (b[:,0,:]+2*sum((-1)**k*b[:,k,:] for k in range(1,i))).flat)
    if terminal:
        f=b.sum(axis=0)
        assert all(x==0 for x in f[:,0]+2*sum((-1)**k*f[:,k] for k in range(1,n)))
    if parity>=0:
        assert not b[:,:,1-parity::2].any()
        v=sum((-1)**k*b[k] for k in range(d))
        assert not np.delete(v,parity,axis=1).any()
    rows={}
    for k in range(d):
        for j in range(n):
            l=b[k,:,j]
            if l.any():
                coeff=list(reversed(l[1:]))+list(l)
                rows[k,0,j]=arb_poly(coeff)*(ONE*(1+(j>0))/D)
    return P(i-1,rows)


def inverse_test(upper,F,km,z,r,shift):
    """Restrict modes to an ellipse. Bound the square of cross interaction
    by the full norm of (potential + shift)u on the low space.
    """
    rhs=upper*2-F*2
    assert (arb('1.6')-2*F.upper()-z)>-11
    V=rhs-(rhs+shift)*(rhs+shift)*(ONE/(r*r-11))
    modes=[]
    for n in range(1 if not km else r*1000//km+1):
        for m in range(3*r+1):
            w=(m*PI/9)**2+(ONE*n*km/1000)**2
            if not (w>=r*r):
                modes.append((m,n,w))
    n=len(modes)
    moment=cache(V.moment)
    def a(i,j):
        x,y,k=modes[i]
        s,t,_=modes[j]
        entry=sum(moment(m,l) for m in (x+s,abs(x-s)) for l in (y+t,abs(y-t)))/4
        if i==j:
            entry+=(k-z)/(1+(x>0))/(1+(y>0))
        return entry
    A=[[a(i,j) for i in range(n)] for j in range(n)]
    # Trial change of basis only. Strict diagonal dominance of R^t A R
    # proves invertibility of R and determines the inertia of A.
    trial=eigh(np.array([[float(x) for x in row] for row in A]))[1]
    R=arb_mat(np.rint(trial*10**9).astype(np.int64).tolist())
    B=R.transpose()*arb_mat(A)*R
    neg=0
    for i in range(n):
        d=sum(abs(B[i,j]) for j in range(n) if i!=j)
        assert abs(B[i,i])>d
        if B[i,i]<0:
            neg+=1
    return neg,n

def run(path):
    buf=Path(path).read_bytes()
    print("witness", hashlib.sha256(buf).hexdigest())
    lines=[json.loads(line) for line in buf.splitlines()]
    assert len(lines)==26
    b=input_series([[[i] for i in lines[0][0]]])
    assert arb(9)/2-b.upper()>arb('.8')
    p=b+P(0,{(0,j,0):arb_poly([arb('4.5')]) for j in [0,1]})
    normal=b.lap(True)+p*p-P(0,{(0,0,0):arb_poly([ONE/9]),
                              (0,1,0):arb_poly([81])})
    assert normal.num()<LET
    print("upper residual including norm rounding",normal.num())
    X,Y,lam=lines[1]
    f=input_series(X,0)
    g=input_series(Y,1)
    assert all(type(l) is int for l in lam)
    w=P(0,{(i,0,0):arb_poly([ONE*l/D]) for i,l in enumerate(lam)})
    w0=f.at(-1)
    G=g.at(-1)
    assert w0.num()-arb('3e-18')>2 and w0.upper()<arb(10)/3
    assert arb('.99')+arb('3e-18')<G.num()<arb('1.01')
    assert (f-w0).upper()<arb('.13') and f.upper()<arb('3.4')
    assert g.upper()<arb('1.81') and f.lap().num()<arb('.08')
    assert (g.lap()-G).num()<arb('.02')
    for v in (f,g):
        assert v.dt().upper()<1 and v.dt().lap().num()<1
    assert (w-arb('2.685')).upper()<arb('.065')
    assert (w.dt()+arb('.75')).upper()<arb('.25')
    assert (w-w.at(-1)).upper()<arb('.13')
    assert abs(w.at(-1).number()-arb('2.74'))<arb('.01')
    rx=f.lap(True)+f.lap()*w+(p*2-f)*f-g*g*linear(1,1)*arb('0.1')
    ry=g.lap(True)+g.lap()*w+(p-f)*g*2
    for v,u in ((rx,f),(ry,g)):
        assert v.num()+2*LET*u.num()<arb("1e-6")
        assert v.dt().num()+2*LET*u.dt().num()<arb("1e-4")
    assert inverse_test(p,w0,0,arb('-2.8')+2*LET,13,3)[0]==0
    assert inverse_test(p,w0,0,arb('3.4')+2*LET,13,-1)[0]<=1
    assert w.at(arb('.93')).number()>arb('2.6249')
    assert w.at(arb('.95')).number()<arb('2.6239')
    print('small residual components',rx.num(),ry.num())
    old=(f+g*arb('.44')).at(arb('.94'))
    last=1620
    ns=[]
    print('high   low   dim    inertia (-)     relative residual (bound / allowance)')
    for i,(hi,lo,block) in enumerate(lines[2:]):
        assert type(hi) is int and type(lo) is int and hi==last and 320<=lo<hi
        last=lo
        trial=input_series(block,terminal=lo==320)
        assert (trial.at(-1)-old).upper()<(ONE/200 if i==0 else ONE/1000)
        old=trial.at(1)
        ft=trial.at(0)
        assert ft.num()-arb('3e-18')-(trial-ft).num()>ONE/2 and trial.upper()<arb('5.5')
        k=linear(hi+lo,lo-hi)*(ONE/2000)
        gap=ONE*([1]*4+[2]*4+[4]*4+[6]*12)[i]/10
        eq=trial.lap(True)+trial.lap()*(k*k)+(p*2-trial)*trial
        ratio=400*(eq.num()+2*LET*trial.num())/gap**2
        assert ratio<1
        z=gap+2*(trial-ft).upper()+2*LET
        assert z<arb('1.6')
        r,c= ((12,3) if i==0 else (10,arb("2.5")) if i<7
              else (7,arb("1.5")) if i<13 else (6,1))
        neg,n=inverse_test(p,ft,lo,z,r,c)
        assert neg<=1
        ns.append(n)
        print("%4d  %4d  %4d  %6d       %14s"%(hi,lo,n,neg,ratio.str(7)))
    assert last==320
    print('PASS: alternate high-mode bound and interval congruences, max dimension',max(ns))


if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else
        Path(__file__).resolve().parents[1]/"data"/"wave.txt")
