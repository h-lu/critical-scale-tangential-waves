module
public import Proofs.Certificate.MeanSquare
public import Proofs.Certificate.Bounds

/-! A uniform real statement of the finite panel inequalities. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Finset

def size (m : ℕ) (f : ℕ → ℕ → ℤ) (u : Tables) : ℝ := (weightSum m f u:ℝ)/D
def meanFloor (u : Tables) := ((meanTerm (u.headD []):ℝ) - meanSum u.tail)/D

def TraceZero (m : ℕ) (u : Tables) := ∀ l ∈ u, ∀ x ∈ l,
  edge (unit 0) 0 m x = 0 ∧ edge (normal 0) 0 m x = 0

lemma total_eq (B : ℕ → ℤ) (i : ℕ) : totalBound B i = ∑ j ∈ range i, B j := by
  induction i with
  | zero => simp [totalBound]
  | succ i ih => rw [totalBound,ih,sum_range_succ]

namespace Panel
variable {v : Panel} {d J z : ℤ} {B : ℕ → ℤ}

structure Legal (v : Panel) (δ j a : ℝ) : Prop where
  gap : 1/10 ≤ δ
  small : δ ≤ 6/10
  jlow : 1 ≤ j
  jhigh : j ≤ 2
  pos : 0 < v.lo
  strict : v.lo < v.hi
  top : v.hi ≤ 2000
  length : 630 ≤ (v.lo:ℝ)*j
  cap : a ≤ 13/10
  dim : v.u.length = 4
  shape : v.grid.Fits v.u
  trace : TraceZero 39 v.u
  value : size 39 unit v.u ≤ 11/2
  normal : size 39 Certificate.normal v.u ≤ 10000
  drift : 2 * size 39 unit v.u.tail + 1/10^6 + δ ≤ a
  mean : 1/20 ≤ meanFloor v.u
  residual : ∀ {t : ℝ}, |t| ≤ 1 → avg (fun x => v.R t x ^ 2) ≤ δ^4/(10^6*j)

set_option maxHeartbeats 800000 in
theorem Passed.legal (h : v.Passed d J z B) : v.Legal (d/10) J (z/100000) := by
  have hd := h.data
  simp only [basics,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,closed,
    beq_iff_eq,Int.ofNat_eq_natCast] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,hd⟩,he⟩,hW⟩,hN⟩,hD⟩,hM⟩ := hd
  have hf : v.grid.Fits v.u := by
    refine ⟨by change 32 ≤ 39; decide,fun i => ?_⟩
    cases hi : v.u[i]? with
    | none => exact Nat.zero_le _
    | some t => exact (he t (List.mem_of_getElem? hi)).1
  have hp := h.cost
  simp only [compatible,decide_eq_true_eq,total_eq] at hp
  rify at h₁ h₂ h₃ h₄ h₈ h₉ hW hN hD hM hp
  refine ⟨by linarith only [h₁],by linarith only [h₂],h₃,h₄,h₅,h₆,h₇,h₈,
    by linarith only [h₉],hd,hf,fun l hl => (he _ hl).2,?_,?_,?_,?_,?_⟩
  · rw [size,D_cast]
    rw [D_cast] at hW
    linarith only [hW]
  · rw [size,D_cast]
    rw [D_cast] at hN
    linarith only [hN]
  · rw [size,D_cast]
    linarith only [hD]
  · rw [meanFloor,D_cast]
    rw [D_cast] at hM
    linarith only [hM]
  intro t ht
  refine (residual_avg hf hd.le h.moment ht).trans ?_
  rw [le_div_iff₀ (by linarith only [h₃])]
  rw [Int.cast_sum]
  linarith only [hp]

end Panel
end Tangential.Certificate
