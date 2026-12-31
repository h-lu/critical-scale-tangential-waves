module
public import Proofs.StressIso.Coordinates

/-! The weak domain and the entire Hilbert space give the same fields, with equivalent norms. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {c : Cells} {T k : ℝ} {x : H T} {v : GraphJet}
variable (b : Frame c T)

lemma realize (hs : Scale T k) (x : H T) :
    ∃ v, GraphDomain v ∧ Image k x (graphOp c.upper k v) ∧ v.1.1 = stretch k⁻¹ (b.B x) := by
  obtain ⟨u,hu⟩ := b.approximate x
  obtain ⟨v,hv,he⟩ := graph_limit hu (inv_pos.mpr hs.pos) hs.inv
  refine ⟨v,hv.domain,(image_iff b hs hv.domain).mpr ?_,he⟩
  rw [he,Image,stretch_back hs.pos]
  exact b.R_ae _

lemma fixed (hs : Scale T k) (hv : GraphDomain v) (he : EvenZ v.1.1)
    (hx : Image k x (graphOp c.upper k v)) : b.act .reverse x = x := by
  apply b.R_injective
  rw [b.act_R]
  exact (inverse b hs hv hx).even b hs (first hv).2.1.1 he

include b in
theorem estimates (hs : Scale T k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : GraphJet) (x : H T), GraphDomain v →
      Image k x (graphOp c.upper k v) →
      graphNorm v ≤ C * ‖x‖ ∧ ‖x‖ ≤ C * graphNorm v := by
  obtain ⟨A,hA,h₁⟩ := b.graph_upper (inv_pos.mpr hs.pos) hs.inv
  obtain ⟨B,_,h₂⟩ := b.graph_lower (inv_pos.mpr hs.pos) hs.inv
  refine ⟨max A B,hA.trans_le (le_max_left ..),fun v x hv hx => ?_⟩
  obtain ⟨u,hu⟩ := b.approximate x
  obtain ⟨w,hw,he⟩ := graph_limit hu (inv_pos.mpr hs.pos) hs.inv
  have hi : Image k (b.R x) w.1.1 := by
    rw [he,Image,stretch_back hs.pos]; exact b.R_ae x
  rw [norm_congr b.lines hv hw.domain ((inverse b hs hv hx).cancel hs hi)]
  constructor
  · refine (le_of_tendsto_of_tendsto' hw.norm (hu.norm.const_mul A) ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
    intro n
    have hh : Core T (b.B (b.input (u n))) := by rw [b.B_val]; exact (u n).good
    have hh' := h₁ _ hh
    rw [b.B_val] at hh'
    exact hh'
  refine (le_of_tendsto_of_tendsto' hu.norm (hw.norm.const_mul B) ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (graphNorm_nonneg _))
  intro n
  have hh : Core T (b.B (b.input (u n))) := by rw [b.B_val]; exact (u n).good
  have hh' := h₂ _ hh
  rw [b.B_val] at hh'
  exact hh'

end Tangential.StressGraph
