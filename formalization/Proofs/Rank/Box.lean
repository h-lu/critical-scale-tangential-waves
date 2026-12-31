module
public import Proofs.Rank.Machine
public import Mathlib.Data.Rat.Cast.Order

/-! Rational endpoint enclosures. The first and last columns of A bound
the decreasing part of the budget. The column S bounds the overlap. -/
@[expose] public section
namespace Tangential.Rank

def rateQ (n : ℕ) : ℚ := (n:ℚ)/64
def unitQ (n : ℕ) : ℚ := (n:ℚ)/10000000000
def ampQ (i : Input) : ℚ := (i.m:ℚ)/1000000
def parQ (i : Input) : ℚ := (i.g:ℚ)/2000

def prodQ (t : ℚ) (n : ℕ) := 4*(7/20-t)*((n:ℚ)/D)
def minQ (t : ℚ) (a b : ℕ) := min (prodQ t (low a b)) (prodQ t (high a b))
def maxQ (t : ℚ) (a b : ℕ) := max (prodQ t (low a b)) (prodQ t (high a b))
def belowQ (u : ℕ) := minQ (rateQ u) (6*u) 64
def aboveQ (u : ℕ) := maxQ (rateQ u) (6*u) 64

def loQ (u v : ℕ) :=
  let a := min (belowQ u) (belowQ v)
  if rateQ u ≤ 31/60 ∧ 31/60 ≤ rateQ v then min a (minQ (31/60) 31 10) else a
def hiQ (u v : ℕ) := max (aboveQ u) (aboveQ v)

structure Box where
  v : ℕ
  A : ℕ
  B : ℕ
  S : ℕ

def Rlo (i : Input) (w : Box) :=
  unitQ w.A + (rateQ i.u-11/5)/125 + loQ i.u w.v
def Rhi (i : Input) (w : Box) :=
  unitQ w.B + (rateQ w.v-11/5)/125 + hiQ i.u w.v

def Fits (i : Input) (w : Box) : Prop :=
  1/20 ≤ parQ i ∧ parQ i ≤ 3/2 ∧
  (unitQ w.A)^2*(1+10*rateQ w.v/9) ≤ (5/11)^2 ∧
  (5/11)^2 ≤ (unitQ w.B)^2*(1+10*rateQ i.u/9) ∧
  (unitQ w.S)^2*(1+5*rateQ w.v/12) ≤ 1 ∧
  0 < Rlo i w ∧ 1 ≤ Rlo i w*ampQ i ∧
  409/240 - 2*unitQ w.S/Rhi i w ≤ 2*(21/10)*parQ i-(21/10)^2-1/250

instance (i : Input) (w : Box) : Decidable (Fits i w) := by unfold Fits; infer_instance

end Tangential.Rank
