module
public import Proofs.PhaseGraph.Center

/-! Strong continuity of translation at a smooth graph input, by its scalar overlap. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

lemma overlap (w : D T) :
    Tendsto (fun t => ⟪b.act (.rotate t) (D.embed w),D.embed w⟫)
      (𝓝 0) (𝓝 (‖D.embed w‖^2)) := by
  obtain ⟨C,hC⟩ := w.good.decay.bounded
  rw [← real_inner_self_eq_norm_sq,pair_of_ae (D.ae w) (D.ae w)]
  have he (t : ℝ) : ⟪b.act (.rotate t) (D.embed w),D.embed w⟫ =
      pair (some T) (shift w.val t) w.val := by
    rw [b.act_embed,pair_of_ae (D.ae _) (D.ae w)]
    rfl
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => C*|w.val p|)
    (Eventually.of_forall fun t =>
      ((w.good.rotate t).smooth.continuous.mul w.good.smooth.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun p => ?_)
    (w.good.localized.integrable.abs.const_mul _) (Eventually.of_forall fun p => ?_)
  · rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _ trivial) (abs_nonneg _)
  have h : Tendsto (fun t => (p.1,p.2+t)) (𝓝 (0:ℝ)) (𝓝 p) := by
    simpa using (continuous_const (y:=p.1)).prodMk (continuous_const (y:=p.2) |>.add
      continuous_id') |>.tendsto (0:ℝ)
  exact ((w.good.smooth.continuous.tendsto _).comp h).mul_const _

lemma strong (hx : Core T (b.B x)) :
    Tendsto (fun t => b.act (.rotate t) x) (𝓝 0) (𝓝 x) := by
  have hi : Tendsto (fun t => ⟪b.act (.rotate t) x,x⟫) (𝓝 0) (𝓝 (‖x‖^2)) := by
    rw [← b.represented hx]
    exact overlap b (b.opCore _)
  have hn : Tendsto (fun t => ‖b.act (.rotate t) x - x‖^2) (𝓝 0) (𝓝 0) := by
    simp_rw [norm_sub_sq_real,b.act_norm]
    convert (tendsto_const_nhds (x:=‖x‖^2) |>.sub (hi.const_mul 2)).add_const (‖x‖^2) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using hn.sqrt

end Tangential.PhaseGraph
