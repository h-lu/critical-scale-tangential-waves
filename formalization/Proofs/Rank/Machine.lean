module

/-! Fraction-free elimination for a tridiagonal form with a positive rank-one term.
All tests below reduce on integers in the kernel. The soundness theorem
uses the quadratic form on two variables and its determinant. -/
@[expose] public section
namespace Tangential.Rank

def H : Nat := 96
def P : Nat := 1000000
def D : Nat := 1000000000000000000000000
def N : Nat := 576
def rounds : Nat := 24

def dn (a b : Nat) := a*b/D
def up (a b : Nat) := a*b/D+1

def square (mul : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => let b := square mul n a; mul b b

def low (a b : Nat) :=
  square dn rounds (D*(b*2^rounds-a)/(b*2^rounds))
def high (a b : Nat) :=
  square up rounds (D*(b*2^rounds)/(b*2^rounds+a)+1)

structure Seq where
  y : Nat
  r : Nat
  c : Nat

def Seq.init (mul : Nat → Nat → Nat) (a : Nat) : Seq := ⟨D,a,mul a a⟩
def Seq.next (s : Seq) (mul : Nat → Nat → Nat) : Seq := ⟨mul s.y s.r, mul s.r s.c, s.c⟩

structure Input where
  u : Nat  -- rate in 64ths
  m : Nat  -- amplitude in millionths
  g : Nat  -- cone parameter in 2000ths

structure Geom where
  j : Nat
  lo : Seq
  hi : Seq
  top : Seq

def start (i : Input) : Geom :=
  ⟨0, Seq.init dn (low 3 (5*H^2)), Seq.init up (high 3 (5*H^2)),
    Seq.init up (high i.u (128*H^2))⟩

def Geom.next (s : Geom) : Geom :=
  ⟨s.j+1, s.lo.next dn, s.hi.next up, s.top.next up⟩

def Geom.node (s : Geom) := P*s.lo.y/D

def base (j : Nat) :=
  max ((P*(80*H^4+20*j^2*H^2)-P*j^4)/(80*H^4)) (866000*j/H)
def pot (i : Input) (s : Geom) : Int :=
  (base s.j : Int) - ↑((i.g*i.g)/4 + 19002 + 2*i.m*s.top.y/D)

structure Matrix where
  d : Int
  x : Int
  y : Int
  z : Int
  t : Int

def initial (i : Input) : Matrix :=
  ⟨↑(4000000*812*6*H*P : Nat), 0, 0, ↑((i.g+4200)^2*1000 : Nat), 0⟩

def shift (s : Matrix) (a b l r : Int) : Matrix :=
  let k := s.y + s.z*l
  let d := s.x + (s.y+k)*l + a*s.d
  let z := a*s.z+s.t
  ⟨d, a*d-b*b*s.d-2*b*k*r+r*r*z,r*z-b*k,z,a*z-b*b*s.z⟩

def transfer (i : Input) (s : Geom) (q : Matrix) : Matrix :=
  let m := pot i s
  let c : Int := ↑(6*H^2*P : Nat)
  shift q (c+2*m) (m-c) ↑(2*s.node+s.next.node) ↑(s.node+2*s.next.node)

def nodeOK (s : Geom) := decide (P*s.hi.y ≤ (s.node+2)*D)

def run (i : Input) : Nat → Geom → Matrix → Bool
  | 0, s, q =>
    nodeOK s && decide (s.hi.y*1000000000 ≤ D) &&
    decide (0 ≤ pot i s) && decide (0 ≤ q.x)
  | n+1, s, q =>
    let w := transfer i s q
    nodeOK s && decide (-14000000 ≤ pot i s) && decide (pot i s ≤ 14000000) &&
      decide (0 < w.d) && run i n s.next w

def check (i : Input) := run i N (start i) (initial i)
end Tangential.Rank
