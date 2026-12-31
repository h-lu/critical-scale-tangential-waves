module
public import Proofs.Cubic.Moment

/-! A speed comparison up to the positive level b = -V₋(0)/2. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set
open scoped ContDiff
variable {c : Cells}

def depth (c : Cells) := -(c.lower 0)/2
def rateB (c : Cells) := Real.sqrt (c.depth/2)
def speed (c : Cells) (s : ℝ) :=
  deriv c.lower s ^ 2 - 2/3*(c.lower s+2*c.depth)*(c.lower s-c.depth)^2

namespace Lines
variable (hc : c.Lines)
include hc

lemma depth_pos : 0 < c.depth := half_pos (neg_pos.mpr hc.2.2.2.2.2.2.1)
lemma rateB_pos : 0 < c.rateB := Real.sqrt_pos.mpr (half_pos hc.depth_pos)
lemma rateB_sq : c.rateB ^ 2 = c.depth/2 := Real.sq_sqrt (half_pos hc.depth_pos).le
lemma lower_du (s : ℝ) : HasDerivAt c.lower (deriv c.lower s) s :=
  (hc.2.1.1.differentiable (by decide) s).hasDerivAt
lemma lower_dd (s : ℝ) : HasDerivAt (deriv c.lower) (c.lower s^2-s^2) s := by
  rw [show c.lower s^2-s^2 = deriv (deriv c.lower) s by linarith only [hc.2.1.2.1 s]]
  exact ((show ContDiff ℝ (1+1) c.lower from hc.2.1.1).deriv' |>.differentiable (by decide) s).hasDerivAt
lemma lower_up (s : ℝ) (hs : 0 < s) : 0 < deriv c.lower s := (hc.2.2.2.2.2.2.2.1 s hs).2
lemma lower_incr : StrictMonoOn c.lower (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.2.1.1.continuous.continuousOn
  rw [interior_Ici]
  exact hc.lower_up
lemma lower_center : deriv c.lower 0 = 0 := by
  have h := neg_deriv_even (hc.2.1.1.differentiable (by decide)) hc.lower_confines.2 0
  rw [neg_zero] at h
  linarith
lemma lower_large (s : ℝ) : ∃ R, s < R ∧ c.depth < c.lower R := by
  obtain ⟨d,hd⟩ := hc.lower_confines.lower
  let R := max s (2*c.depth+d)+1
  exact ⟨R,by unfold R; linarith [le_max_left s (2*c.depth+d)],by
    have h := (le_abs_self R).trans (hd R)
    unfold R at h
    linarith [le_max_right s (2*c.depth+d)]⟩

lemma speed_deriv (s : ℝ) :
    HasDerivAt c.speed (2*deriv c.lower s*(c.depth^2-s^2)) s := by
  convert ((hc.lower_dd s).pow 2).sub ((((hc.lower_du s).add_const
    (2*c.depth)).const_mul (2/3)).mul (((hc.lower_du s).sub_const c.depth).pow 2)) using 1
  · rfl
  norm_num; ring

lemma speed_nonneg {s : ℝ} (hs : 0 ≤ s) (hu : c.lower s ≤ c.depth) : 0 ≤ c.speed s := by
  have hd : Differentiable ℝ c.speed := fun x => (hc.speed_deriv x).differentiableAt
  have hb := hc.depth_pos
  rcases le_total s c.depth with h|h
  · have hm : MonotoneOn c.speed (Icc 0 c.depth) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hd.continuous.continuousOn hd.differentiableOn
      rw [interior_Icc]
      intro t ht
      rw [(hc.speed_deriv t).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) (hc.lower_up t ht.1).le)
        (sub_nonneg.mpr (pow_le_pow_left₀ ht.1.le ht.2.le 2))
    have hz : c.speed 0 = 0 := by rw [speed,hc.lower_center,depth]; ring
    exact hz.ge.trans (hm ⟨le_rfl,hb.le⟩ ⟨hs,h⟩ hs)
  obtain ⟨R,hR,hR'⟩ := hc.lower_large s
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hR.le hc.2.1.1.continuous.continuousOn
    (show c.depth ∈ Icc (c.lower s) (c.lower R) from ⟨hu,hR'.le⟩)
  have hm : AntitoneOn c.speed (Ici c.depth) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    rw [interior_Ici]
    intro t ht
    rw [(hc.speed_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hc.lower_up t (hb.trans ht)).le)
      (sub_nonpos.mpr (pow_le_pow_left₀ hb.le (le_of_lt ht) 2))
  refine le_trans ?_ (hm h (h.trans hr.1) hr.1)
  simp only [speed,he,sub_self]
  nlinarith [sq_nonneg (deriv c.lower r)]

end Lines
end Tangential.Cells

