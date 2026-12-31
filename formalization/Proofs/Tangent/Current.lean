module
public import Proofs.Tail.Stress

/-! The conserved pairing of a physical variation with translation,
written in terms of the periodic component of that variation. -/
@[expose] public noncomputable section
namespace Tangential.Tangent
open Set Filter Galerkin MeasureTheory
open scoped Topology ContDiff
variable {c : Cells} {W v : Field} {T a : ℝ}

def current (W v : Field) (a : ℝ) := v*dy (dy W) - dy v*dy W - a • (dy W*dy W)

structure Flow (c : Cells) (T : ℝ) (W v : Field) (a : ℝ) : Prop where
  cell : PositiveCell c.upper W
  period : Period W T
  core : Core T v
  even : EvenZ v
  eq : A c.upper v = (2:ℝ) • (W*v) + (-2*a) • K W

namespace Flow
variable (h : Flow c T W v a) (hc : c.Lines)
include h

lemma lap_eq (p : Pt) :
    lap v p = 2*(c.upper p.1-W p)*v p - 2*a*dy (dy W) p := by
  have he := congrFun h.eq p
  simp only [A,K,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine] at he
  linarith only [he]

include hc

lemma charge_core : Core T (current W v a) := by
  have hd := (h.cell.core hc.isUpper h.period).second
  exact ((h.core.mul hd.second).sub (h.core.second.mul hd)).sub ((hd.mul hd).smul a)

lemma current_eq (p : Pt) :
    dy (current W v a) p = (dx (dx v)*dy W - v*dx (dx (dy W))) p := by
  have hd := (h.cell.core hc.isUpper h.period).second
  have hv := h.core
  rw [current,dy_sub ((hv.mul hd.second).sub (hv.second.mul hd)).diff
      ((hd.mul hd).smul a).diff,dy_smul,dy_sub (hv.mul hd.second).diff (hv.second.mul hd).diff,
    dy_mul hv.diff hd.second.diff,dy_mul hv.second.diff hd.diff,dy_mul hd.diff hd.diff]
  have he := h.lap_eq p
  have hg := h.cell.lap_dy_eq hc.isUpper p
  simp only [lap,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at he hg ⊢
  linear_combination v p * hg - dy W p * he

lemma conservation (z : ℝ) : HasDerivAt (sectionInt (current W v a)) 0 z := by
  have hd := (h.cell.core hc.isUpper h.period).second
  have hv := h.core
  have hk := h.charge_core hc
  have hh := hk.decay.integral_dy hk.second.decay hk.diff z
  have he := NormalDecay.green_x (c2 hv.smooth) (c2 hd.smooth) hv.decay hv.first.decay
    hv.first.first.decay hd.decay hd.first.decay hd.first.first.decay z
  rw [show dy (current W v a) = _ from funext (h.current_eq hc),
    (hv.first.first.decay.prod hd.decay).int_sub (hv.decay.prod hd.first.first.decay),
    he,sub_self] at hh
  exact hh

lemma value (ht : 0 < T) (h0 : ∀ s, dy W (s,0) = 0) :
    (∫ s, v (s,0)*dy (dy W) (s,0)) =
      -(2*pair (some T) (dy v) (dy W)+a*pair (some T) (dy W) (dy W))/T := by
  have hd := (h.cell.core hc.isUpper h.period).second
  have hv := h.core
  have hk := h.charge_core hc
  have he (z : ℝ) : (∫ s, current W v a (s,z)) = ∫ s, v (s,0)*dy (dy W) (s,0) := by
    have hl := is_const_of_deriv_eq_zero
      (fun t => (h.conservation hc t).differentiableAt)
      (fun t => (h.conservation hc t).deriv) z 0
    refine hl.trans ?_
    simp [sectionInt,current,h0]
  have hm : (∫ x in region (some T), current W v a x) =
      T*(∫ s, v (s,0)*dy (dy W) (s,0)) := by
    have hi := hk.localized.integrable
    unfold IntegrableOn at hi
    rw [measure_region] at hi ⊢
    rw [integral_prod_symm _ hi]
    simp_rw [he]
    rw [setIntegral_const,spanZ,Real.volume_real_Ioo_of_le ht.le,sub_zero,smul_eq_mul]
  have h₁ := (hv.mul hd.second).localized.integrable
  have h₂ := (hv.second.mul hd).localized.integrable
  have h₃ := ((hd.mul hd).smul a).localized.integrable
  unfold IntegrableOn at h₁ h₂ h₃
  have hp := k_pair ht hv (h.cell.core hc.isUpper h.period)
  rw [eq_div_iff ht.ne',mul_comm,← hm]
  rw [current,integral_sub' (h₁.sub h₂) h₃,integral_sub' h₁ h₂]
  simp only [pair,K,Pi.mul_apply,Pi.smul_apply,Pi.neg_apply,mul_neg,integral_neg,smul_eq_mul,
    integral_const_mul] at hp ⊢
  linarith only [hp]

end Flow
end Tangential.Tangent
