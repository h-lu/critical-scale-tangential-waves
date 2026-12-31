module
public import Proofs.Rank.Machine

/-! Fixed-point arithmetic for the bounded part of Appendix A. Superscripts
are avoided in the arithmetic expressions to keep the kernel reductions small. -/
@[expose] public section
namespace Tangential.CrestBox

def S : Nat := 3774873600
def down (a b : Nat) := a*b/S
def up (a b : Nat) := a*b/S+1
def quo (a b : Nat) := a*S/b
def aboveDiv (a b : Nat) := a*S/b+1
def raise (n a : Nat) := n*Rank.D/(Rank.low a S)+1

structure Box where
  x : Nat
  X : Nat
  a : Nat
  A : Nat
  f : Nat
  F : Nat

namespace Box
variable (q : Box)

/-- The two bounds on the potential. -/
def lo := S + down q.x (20*S-q.x) / 80
def hi := S + up q.X (32*S-q.X) / 128 + 1
def u := (10*S-q.X)/20

def exp₁ := up q.A q.X / 2 + 1
def exp₂ := 5*q.X/6 + 1
def exp₃ := 21*q.X/20 + 1
def C := min q.A (max (raise q.F q.exp₁ - (S+q.a)) (raise q.F q.exp₂ - (8*S/3)))
def G := min (65*S/9) (raise (up q.A q.F) q.exp₃)
def B := min ((153*S+13*q.G)/100+1) (5*S/8+q.G/2+1)
def H := min (21*S/10) (max (5*S/4) (9*S/8+7*q.G/50+1))
def Y₀ := min (up q.B q.C) (up q.A q.H)
def Y := if q.x = 0 then q.Y₀ else min q.Y₀ (aboveDiv (q.hi+q.A+q.C-q.f) q.x)

/-- Positive and negative parts of the lower bound on J. -/
def J₁ := 2*q.lo + down q.x q.u + quo q.lo (4*q.F)
def J₂ := 5*q.F/4+1 + S/2
def m := min (2*q.C) (q.J₁-q.J₂)
def neg := q.J₂-q.J₁

def L := down ((20*S-q.X)/5) q.u + 5*down q.f q.a/4 + quo (q.u+down q.lo q.a) (4*q.F)
def P := 3*S/4 - (down q.x q.a + quo S (4*q.F))

def discard :=
  Nat.ble (3*up q.X (up q.A q.A)+2*q.F) (3*q.lo) ||
  Nat.beq q.C 0 ||
  Nat.blt (q.hi+q.A+q.C) (q.f + down q.x (down q.a q.a)) ||
  Nat.blt q.B q.a

def first :=
  Nat.beq q.P 0 || Nat.blt (4*(q.hi + up q.B q.P)) (4*q.f+3*q.a)

def second :=
  Nat.blt (q.neg*(q.B-q.a)*q.C + q.m*q.C*q.A + (2*q.C-q.m)*q.Y*S) (q.L*q.C*S)

def good := q.discard || (q.first && q.second)

def start : Box := ⟨0,3*S,0,5*S/3,0,13*S/3⟩

def lower (i : Nat) : Box :=
  if i = 0 then { q with X := (q.x+q.X)/2 }
  else if i = 1 then { q with A := (q.a+q.A)/2 }
  else { q with F := (q.f+q.F)/2 }

def upper (i : Nat) : Box :=
  if i = 0 then { q with x := (q.x+q.X)/2 }
  else if i = 1 then { q with a := (q.a+q.A)/2 }
  else { q with f := (q.f+q.F)/2 }

end Box
end Tangential.CrestBox
