module
public import Proofs.Upper.Interior

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {u f : Field} {M : ℝ}

lemma collar_constants (d : Domain S) (hM : 0 < M)
    (hf : Sign S f) (hd : ∀ x ∈ frontier S, Defines S x f)
    (hu : ContinuousOn u (closure S)) (hp : ∀ x ∈ S, 0 < u x) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧ ∀ x ∈ S, u x < ε*Real.exp (-K*f x) →
      M ≤ K^2 * gradSq f x - K * lap f x := by
  obtain ⟨r,hr,hsep⟩ := d.wall_separation hf hd hu hp
  obtain ⟨B,hB⟩ := bound_lap d hf.smooth.contDiffOn
  let K := max 1 ((M+B)/(r/2))
  have hk : 1 ≤ K := le_max_left ..
  have hk' := zero_lt_one.trans_le hk
  have hr' := half_pos hr
  have ht : M+B ≤ K*(r/2) := (div_le_iff₀ hr').mp (le_max_right ..)
  obtain ⟨D,hD⟩ := d.compact.exists_bound_of_continuousOn
    (Real.continuous_exp.comp ((continuous_const (y:=-K)).mul hf.smooth.continuous)).continuousOn
  have h0 : 0 < |D|+1 := by positivity
  refine ⟨K,(r/2)/(|D|+1),hk',div_pos hr' h0,fun x hx hs => ?_⟩
  have hv : Real.exp (-K*f x) ≤ |D|+1 := by
    have hv' : |Real.exp (-K*f x)| ≤ D := hD x (subset_closure hx)
    linarith only [hv',le_abs_self (Real.exp (-K*f x)),le_abs_self D]
  have hx' : u x ≤ r/2 := by
    have h := hs.le.trans (mul_le_mul_of_nonneg_left hv (div_pos hr' h0).le)
    rwa [div_mul_cancel₀ _ h0.ne'] at h
  have hw : r/2 ≤ gradSq f x := by linarith only [hsep x (subset_closure hx),hx']
  have hy : M ≤ K*gradSq f x - lap f x := by
    linarith only [ht,mul_le_mul_of_nonneg_left hw hk'.le,(le_abs_self _).trans (hB _ hx)]
  linarith only [mul_le_mul_of_nonneg_left hy hk'.le,mul_le_mul_of_nonneg_right hk hM.le]

lemma collar_lap (hf : ContDiff ℝ ∞ f) (K : ℝ) (x : Pt) :
    lap (fun p => Real.exp (-K*f p)) x =
      Real.exp (-K*f x) * (K^2 * gradSq f x - K * lap f x) := by
  have h₁ (t : ℝ) := ((hasDerivAt_id' t).const_mul (-K)).exp
  have h₂ (t : ℝ) := (h₁ t).mul_const (-K*1)
  change lap ((fun t => Real.exp (-K*t)) ∘ f) x = _
  rw [lap_comp (hf.of_le (by simp)).contDiffAt h₁ h₂]
  ring

lemma collar_out (d : Domain S) (hf : ContDiff ℝ ∞ f) {K : ℝ} (hK : 0 < K)
    {x : Pt} (hx : x ∈ frontier S) (hd : Defines S x f) :
    Iteration.Out S (fun t => Real.exp (-K*f t)) x f < 0 := by
  have h₁ (t : ℝ) := ((hasDerivAt_id' t).const_mul (-K)).exp
  have he := defining_inward hd
  rw [map_neg,neg_lt_zero] at he
  have hv := hf.differentiable (by simp) x
  change Iteration.Out S ((fun t => Real.exp (-K*t)) ∘ f) x f < 0
  rw [out_comp d hx.1 hv.differentiableWithinAt h₁,Iteration.Out,
    hv.hasFDerivAt.hasFDerivWithinAt.fderivWithin (d.unique _ hx.1)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
    (by simpa using neg_lt_zero.mpr hK)) he

end Tangential.Wall
