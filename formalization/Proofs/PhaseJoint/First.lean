module
public import Proofs.PhaseDecay.Forced

/-! Joint differentiability from the parameter derivative and continuity of the normal derivative. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

def total (f : E → Line) (z : E × ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  (PhaseDecay.grad f z).comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (dn f z.1 z.2) • ContinuousLinearMap.snd ℝ E ℝ

lemma normal_part (h : Family U f) (hp : p ∈ U) (s : ℝ) :
    HasFDerivAt (fun z : E × ℝ => f z.1 z.2 - f z.1 s)
      ((dn f p s) • ContinuousLinearMap.snd ℝ E ℝ) (p,s) := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : ∀ᶠ z : E × ℝ in 𝓝 (p,s),
      z.1 ∈ U ∧ ‖dn f z.1 z.2 - dn f p s‖ ≤ ε := by
    filter_upwards [continuousAt_fst.eventually (h.opened.mem_nhds hp),
      (h.d.param.base.at_point hp s).eventually (Metric.ball_mem_nhds _ hε)] with z hz hv
    rw [dist_eq_norm] at hv
    exact ⟨hz,hv.le⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp hc
  filter_upwards [Metric.ball_mem_nhds (p,s) hδ] with z hz
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hz
  have hd := hz
  have hl (t) (ht : t ∈ Metric.ball s δ) :
      z.1 ∈ U ∧ ‖dn f z.1 t - dn f p s‖ ≤ ε :=
    hb (y:=(z.1,t)) (Prod.dist_eq.trans_lt (max_lt hd.1 (Metric.mem_ball.mp ht)))
  let F : Line := fun t => f z.1 t - dn f p s*t
  have hv (t) (ht : t ∈ Metric.ball s δ) :
      HasDerivAt F (dn f z.1 t - dn f p s) t := by
    simpa only [mul_one,F,Pi.sub_def] using! (h.normal z.1 (hl t ht).1 t).sub
      ((hasDerivAt_id' t).const_mul (dn f p s))
  have he := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hv t ht).hasDerivWithinAt) (fun t ht => (hl t ht).2)
    (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr hd.2)
  have hh : ‖z.2-s‖ ≤ ‖z-(p,s)‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left hh hε.le))
  change ‖f z.1 z.2 - f z.1 s - (f p s - f p s) - dn f p s * (z.2 - s)‖ ≤ _
  unfold F
  exact le_of_eq (congrArg norm (by ring))

lemma joint (h : Family U f) {z : E × ℝ} (hz : z.1 ∈ U) :
    HasFDerivAt (Function.uncurry f) (total f z) z := by
  have hs := (h.param.base.diff hz z.2).hasFDerivAt.comp z hasFDerivAt_fst
  have ht := hs.add (normal_part h hz z.2)
  refine ht.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [Function.uncurry]

lemma total_apply (f : E → Line) (z w : E × ℝ) :
    total f z w = step w.1 f z.1 z.2 + w.2 * dn f z.1 z.2 := by
  simp [total,PhaseDecay.grad,step,mul_comm]

end Tangential.PhaseJoint
