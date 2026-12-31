module
public import Proofs.Certificate.Circuit

/-! The scalar checks for a regular panel. Units are 1/10 for the
gap and 1/100000 for the spectral threshold. -/
@[expose] public section
namespace Tangential.Certificate

def weightSum (m : Nat) (f : Nat → Nat → Int) : Tables → Nat
  | [] => 0
  | u :: l => tableWeight m f 0 u + weightSum m f l

def meanTerm : Table → Int
  | [] => 0
  | u :: _ => 4 * entry u

def meanSum : Tables → Int
  | [] => 0
  | u :: l => (meanTerm u).natAbs + meanSum l

def closed (m : Nat) (t : Table) :=
  t.all (fun x => edge (unit 0) 0 m x == 0 && edge (normal 0) 0 m x == 0)

def totalBound (B : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => totalBound B i + B i

namespace Panel

def basics (v : Panel) (d J z : Int) :=
  decide (1 ≤ d) && decide (d ≤ 6) && decide (1 ≤ J) && decide (J ≤ 2) &&
  decide (0 < v.lo) && decide (v.lo < v.hi) && decide (v.hi ≤ 2000) &&
  decide (630 ≤ v.lo*J) && decide (z ≤ 130000) &&
  decide (v.u.length = 4) &&
  v.u.all (fun t => decide (t.length ≤ v.n+1) && closed 39 t) &&
  decide (2 * Int.ofNat (weightSum 39 unit v.u) ≤ 11*D) &&
  decide (Int.ofNat (weightSum 39 normal v.u) ≤ 10000*D) &&
  decide (2 * Int.ofNat (weightSum 39 unit v.u.tail) + 10^12 + d*10^17 ≤ z * 10^13) &&
  decide (D ≤ 20*(meanTerm (v.u.headD []) - meanSum v.u.tail))

def compatible (d J : Int) (B : Nat → Int) :=
  decide (7 * totalBound B 7 * J ≤ d^4*10^14)

structure Passed (v : Panel) (d J z : Int) (B : Nat → Int) : Prop where
  data : v.basics d J z = true
  cost : compatible d J B = true
  moment : ∀ i < 7, v.check i (B i) = true

theorem pass {v : Panel} {d J z : Int} {B : Nat → Int}
    (h : v.basics d J z = true) (g : compatible d J B = true)
    (h₀ : v.check 0 (B 0) = true) (h₁ : v.check 1 (B 1) = true)
    (h₂ : v.check 2 (B 2) = true) (h₃ : v.check 3 (B 3) = true)
    (h₄ : v.check 4 (B 4) = true) (h₅ : v.check 5 (B 5) = true)
    (h₆ : v.check 6 (B 6) = true) : v.Passed d J z B := by
  refine ⟨h,g,?_⟩
  intro i hi
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆

end Panel
end Tangential.Certificate
