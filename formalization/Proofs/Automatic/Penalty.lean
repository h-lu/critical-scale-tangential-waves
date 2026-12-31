module
public import Proofs.Automatic.Consequences

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {w P f : Field} {r t : ℝ} {x z : Pt}

lemma outward_max (s : State S r P w) (hx : x ∈ frontier S)
    (hd : Defines S x f) {u : Field} (hu : ContDiff ℝ ∞ u)
    (hm : IsLocalMaxOn (w-u) (closure S) x) : fderiv ℝ u x (grad f x) ≤ 0 := by
  have he := (s.smooth.differentiableOn (by simp) x hx.1).hasFDerivWithinAt.sub
    (hu.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have hh := hm.hasFDerivWithinAt_nonpos he (cone hd (defining_inward hd))
  rw [map_neg,sub_apply,normal_zero s.wall hx hd,zero_sub,neg_neg] at hh
  exact hh

def penalty (f : Field) (z : Pt) (t : ℝ) := t • rad2 z + t^2 • f

lemma penalty_smooth (hf : ContDiff ℝ ∞ f) (z : Pt) (t : ℝ) :
    ContDiff ℝ ∞ (penalty f z t) :=
  ((smooth_rad2 z).const_smul t).add (hf.const_smul (t^2))

lemma penalty_lap (hf : ContDiff ℝ ∞ f) (z : Pt) (t : ℝ) (x : Pt) :
    lap (penalty f z t) x = t*4+t^2*lap f x := by
  have ha : ContDiff ℝ 2 (t • rad2 z) := (c2 (smooth_rad2 z)).const_smul t
  have hb : ContDiff ℝ 2 (t^2 • f) := (c2 hf).const_smul (t^2)
  rw [penalty,lap_add ha.contDiffAt hb.contDiffAt,lap_smul,lap_smul,Pi.smul_apply,
    Pi.smul_apply,lap_rad2]
  rfl

lemma penalty_out (hd : Defines S z f) (ht : 0 < t) :
    0 < fderiv ℝ (penalty f z t) z (grad f z) := by
  have hv := defining_deriv hd
  have hu := (smooth_rad2 z).differentiable (by simp) z
  have he := (hu.hasFDerivAt.const_smul t).add (hv.hasFDerivAt.const_smul (t^2))
  have hh := defining_inward hd
  rw [map_neg,neg_lt_zero] at hh
  have hz : fderiv ℝ (rad2 z) z (grad f z) = 0 := by
    simp [gradient_apply hu,grad,dx_rad2,dy_rad2,dot2]
  erw [he.fderiv,add_apply,smul_apply,
    smul_apply,hz,smul_zero,zero_add,smul_eq_mul]
  exact mul_pos (sq_pos_of_pos ht) hh

lemma State.penalize (s : State S r P w) (hz : z ∈ frontier S) (hw : w z = 1)
    (hs : Sign S f) (hd : ∀ x ∈ frontier S, Defines S x f) (ht : 0 < t) :
    ∃ x ∈ S, rad2 z x ≤ -t*f x ∧
      (P x-w x)*w x ≤ r^2*(t*4+t^2*lap f x) := by
  have hp := penalty_smooth hs.smooth z t
  obtain ⟨x,hx,hm⟩ := s.dom.compact.exists_isMaxOn ⟨z,hz.1⟩
    (s.continuous.sub hp.continuous.continuousOn)
  have he : (w-penalty f z t) z = 1 := by simp [penalty,hw,(hd z hz).1]
  have hb : w x-(t*rad2 z x+t^2*f x) ≥ 1 := he.ge.trans (hm hz.1)
  have hl : rad2 z x ≤ -t*f x := by
    rw [← mul_le_mul_iff_right₀ ht]
    linarith only [hb,s.unit _ hx]
  have hi : x ∈ S := by
    by_contra hn
    have hx' : x ∈ frontier S := ⟨hx,fun h => hn (interior_subset h)⟩
    rw [(hd x hx').1,mul_zero] at hl
    have heq : x = z := by_contra fun h => (rad2_pos h).not_ge hl
    subst x
    exact (penalty_out (hd z hz) ht).not_ge
      (outward_max s hz (hd z hz) hp hm.isLocalMaxOn)
  have hN := s.dom.opened.mem_nhds hi
  have hp' : IsLocalMax (w-penalty f z t) x :=
    hm.isLocalMax (mem_of_superset hN subset_closure)
  have hc := (s.reg hi).continuousAt.sub hp.continuous.continuousAt
  have hh : lap (w-penalty f z t) x ≤ 0 := lap_nonpos hc hp'
  rw [lap_sub ((s.reg hi).of_le (by simp)) (c2 hp).contDiffAt,penalty_lap hs.smooth] at hh
  exact ⟨x,hi,hl,(s.pde _ hi).ge.trans
    (mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) (sq_nonneg _))⟩

end Tangential.Wall.Automatic
