module
public import Proofs.Direction.Weights

/-! Differentiating the reciprocal square root preserves the inverse section scale. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


lemma inverse_jets {S : Set ℝ} {N B : Line} {δ : ℝ} (hd : ContDiff ℝ ∞ N)
    (hp : ∀ z ∈ S, 0 < B z) (hδ : 0 < δ) (hl : ∀ z ∈ S, δ * B z ≤ √(N z))
    (hb : ∀ n, JetBound n S (fun _ z => B z ^ 2) (fun _ => N)) (n : ℕ) :
    JetBound n S (fun _ z => (B z)⁻¹) (fun _ => invLength N) := by
  have hN (z) (hz : z ∈ S) : 0 < N z :=
    Real.sqrt_pos.mp ((mul_pos hδ (hp z hz)).trans_le (hl z hz))
  have hi (_ : ℝ) (z) (hz : z ∈ S) := invLength_smooth hd (hN z hz)
  have hd' : ContDiff ℝ ∞ (deriv N) := ContDiff.deriv' (by simpa using hd)
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    refine ⟨δ⁻¹, by positivity,fun s z hz => ?_⟩
    simp only [iteratedDeriv_zero,invLength,abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 (hN z hz)))]
    rw [← mul_inv]
    exact one_div_le_one_div_of_le (mul_pos hδ (hp z hz)) (hl z hz) |>.trans_eq
      (by rw [one_div]) |>.trans' (by rw [one_div])
  | succ n ih =>
    intro k hk
    by_cases h : k ≤ n
    · exact ih k h
    obtain rfl : k = n+1 := by omega
    have hj : JetBound n S (fun _ z => B z ^ 2) (fun _ => deriv N) := by
      intro j hj
      simpa only [iteratedDeriv_succ'] using hb (n+1) (j+1) (by omega)
    have h2 := ih.mul ih hi hi
    have h3 := h2.mul ih (fun s z hz => (hi s z hz).mul (hi s z hz)) hi
    have h4 := h3.mul hj (fun s z hz => ((hi s z hz).mul (hi s z hz)).mul (hi s z hz))
      (fun _ _ _ => hd'.contDiffAt)
    obtain ⟨C,hC,hb'⟩ := h4 n le_rfl
    refine ⟨|-1/2| * C, by positivity,fun s z hz => ?_⟩
    let G := fun t => invLength N t * invLength N t * invLength N t * deriv N t
    have he : deriv (invLength N) =ᶠ[𝓝 z] fun t => (-1/2) * G t := by
      filter_upwards [hd.continuous.continuousAt.eventually (lt_mem_nhds (hN z hz))]
        with t ht using invLength_diff hd ht
    have di := hi s z hz
    have dg : ContDiffAt ℝ ∞ G z := ((di.mul di).mul di).mul hd'.contDiffAt
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_const_mul _
      (dg.of_le (by simp)),abs_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (hb' s z hz).trans_eq
    have hbz := (hp z hz).ne'
    field_simp

end Tangential.Deformation

