module
public import Proofs.GrowthWeight.Limit
public import Proofs.Data.Weight

/-! Weighted rigidity by a strict margin in the one-dimensional inequality. -/
@[expose] public noncomputable section
namespace Tangential.GrowthWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE GrowingFlux Transverse LiftGap

variable {m r p a : Line} {δ ν l : ℝ}

theorem Slope.vanish (h : Slope ν r p) (hr : Continuous r) (hm : Continuous m)
    (hg : Growth ν m) (he : Poincare δ r m) (hd : 0 < δ) : m = 0 := by
  have hi := h.int hm hg
  have hh := h.pass hr hm hg he
  obtain ⟨B,hB⟩ := h.bounded
  have hj : Integrable (fun z => (r z*p z*m z)^2) := by
    refine (hi.const_mul (B^2)).mono'
      (((hr.mul h.reg.continuous).mul hm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),mul_assoc,mul_pow,← sq_abs (r z)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB z) 2) (sq_nonneg _)
  have hp (z : ℝ) : (deriv p z*m z)^2 ≤ (r z*p z*m z)^2 := by
    rw [mul_pow,mul_pow (r z*p z),← sq_abs (deriv p z)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h.der z) 2) (sq_nonneg _)
  have hk : Integrable (fun z => (deriv p z*m z)^2) :=
    hj.mono' (((h.reg.continuous_deriv (by simp)).mul hm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp z)
  have hz : (∫ z, (p z*m z)^2) = 0 := by
    have ht := hh.trans (integral_mono hk hj hp)
    refine le_antisymm (nonpos_of_mul_nonpos_right ?_ hd) (integral_nonneg fun z => sq_nonneg _)
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (p z*m z)) hi).mp hz
  refine (hm.ae_eq_iff_eq volume continuous_const).mp ?_
  filter_upwards [hae] with z hz
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hz)).resolve_left (h.pos z).ne'

lemma shade_smooth (d : ℝ) : ContDiff ℝ ∞ (Data.shade d) :=
  (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (by intro z; change 1+z^2 ≠ 0; positivity))).exp

lemma constant (hl : 0 < l) (hν : ν < l) :
    Slope ν (fun _ => l) (Data.shade l) := by
  have hh := Data.shade_weight hl
  exact ⟨shade_smooth _,hh.pos,⟨|l|,fun _ => le_rfl⟩,hh.slope,
    l,hl,hν,1,one_pos,fun z => by rw [one_mul]; exact Data.shade_le hl z⟩

lemma distance (ha : ContDiff ℝ ∞ a) (hr : ∀ z, |deriv a z| ≤ r z)
    (hb : ∃ B, ∀ z, |r z| ≤ B) {d C : ℝ} (hd : 0 < d) (hν : ν < d)
    (hl : ∀ z, d*|z| - C ≤ |a z|) :
    Slope ν r (Data.shade 1 ∘ a) := by
  have hh := Data.shade_weight one_pos
  refine ⟨(shade_smooth _).comp ha,fun z => hh.pos _,hb,fun z => ?_,
    d,hd,hν,exp C,exp_pos _,fun z => ?_⟩
  · rw [deriv_comp z (hh.smooth.differentiable (by simp) _) (ha.differentiable (by simp) _),abs_mul,mul_comm]
    exact mul_le_mul (hr z) ((hh.slope _).trans_eq (one_mul _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hr _))
  · rw [Function.comp_apply,← exp_add]
    exact (Data.shade_le one_pos _).trans (exp_le_exp.mpr (by linarith [hl z]))

end Tangential.GrowthWeight

