module
public import Proofs.Crest.Potential

/-! A comparison on the positive axis using a weighted derivative that decays at infinity. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

def factor (c : Cells) (s : ℝ) := s*√(c.V s)+3/4
def barrier (c : Cells) (f : Line) : Line := fun s => -s * deriv f s - factor c s*f s

lemma factor_pos {c : Cells} {s : ℝ} (hs : 0 ≤ s) : 0 < factor c s := by
  unfold factor
  positivity

lemma factor_D {c : Cells} (hc : c.Lines) (s : ℝ) :
    HasDerivAt (factor c) (√(c.V s)+s*(deriv c.V s/(2*√(c.V s)))) s :=
  (((hasDerivAt_id' s).fun_mul ((hc.V_even.diff s).hasDerivAt.sqrt
    (Vpos hc s).ne')).add_const (3/4)).congr_deriv (by ring)

lemma factor_bound {c : Cells} (hc : c.Lines) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ factor c s ^ 2 - s^2*c.V s - s*deriv (factor c) s := by
  have hv := Vpos hc s
  have he := Real.sq_sqrt hv.le
  have hh : s * (deriv c.V s / (2*√(c.V s))) ≤ √(c.V s)/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [he,V_slope hc hs]
  rw [(factor_D hc s).deriv,factor]
  linarith only [mul_le_mul_of_nonneg_left hh hs,congrArg (s^2 * ·) he]

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma barrier_D (s : ℝ) : HasDerivAt (barrier c f)
    (-deriv f s - s*deriv (deriv f) s - (deriv (factor c) s * f s + factor c s * deriv f s)) s := by
  have hd := (factor_D h.lines s).differentiableAt.hasDerivAt
  refine (((hasDerivAt_id' s).fun_neg.fun_mul (deriv2 h.fc s)).fun_sub
    (hd.fun_mul (h.fc.diff s).hasDerivAt)).congr_deriv ?_
  ring

lemma barrier_rises {s : ℝ} (hs : 0 < s) (hh : 0 ≤ barrier c f s) :
    0 < deriv (barrier c f) s := by
  have hg : 0 ≤ -deriv f s - s*k s := by
    rw [← h.fc.coord]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.gap s) hs.le)
  have ha := mul_nonneg (factor_pos (c:=c) hs.le).le hh
  have hb := mul_nonneg (factor_bound h.lines hs.le) (h.fp s).le
  unfold barrier at ha
  rw [(h.barrier_D _).deriv,h.ode]
  apply pos_of_mul_pos_right _ hs.le
  linarith only [ha,hb,mul_nonneg hs.le hg,mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos (h.fp s))]

lemma barrier_le {s : ℝ} (hs : 0 < s) : barrier c f s ≤ 0 := by
  by_contra! hp
  have hc : Continuous (barrier c f) :=
    continuous_iff_continuousAt.mpr fun t => (h.barrier_D t).continuousAt
  have hd : Tendsto (fun t => -t * deriv f t) atTop (𝓝 0) := by
    have ht : Tendsto (fun t => t * deriv f t) atTop (𝓝 0) :=
      NormalDecay.limit (h.dd.mul_left NormalBound.fst)
    simpa only [neg_mul,neg_zero] using ht.neg
  apply hp.not_ge
  refine ge_of_tendsto hd ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have hu : barrier c f s - barrier c f t ≤ 0 := by
    refine barrier_nonpos (f:=fun u => barrier c f s - barrier c f u) ht
      (continuous_const.sub hc) (sub_self _).le ?_
    intro u hu he
    have hi := h.barrier_rises (hs.trans_le hu.1) ((sub_eq_zero.mp he) ▸ hp.le)
    exact ⟨_,(h.barrier_D u).differentiableAt.hasDerivAt.const_sub _,neg_lt_zero.mpr hi⟩
  exact (sub_nonpos.mp hu).trans (sub_le_self _ (mul_pos (factor_pos (hs.le.trans ht)) (h.fp _)).le)

theorem tail_rate {s : ℝ} (hs : 0 < s) : s^2*rate f s ≤ s*√(c.V s)+3/4 := by
  have hh := h.barrier_le hs
  rw [barrier,(h.f_D s).deriv,factor] at hh
  apply le_of_mul_le_mul_right _ (h.fp s)
  linarith only [hh]

end Law
end Tangential.Crest
