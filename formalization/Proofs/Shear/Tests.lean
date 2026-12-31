module
public import Proofs.Shear.Differential

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Shear
variable (c : Shear) {S : Set Pt} {u v ψ : Field}

def dom (S : Set Pt) := c.φ ⁻¹' S
lemma opened (hs : IsOpen S) : IsOpen (c.dom S) := hs.preimage c.φ.continuous
lemma mapped (hs : IsOpen S) : MeasurePreserving c.φ (μ (c.dom S)) (μ S) :=
  c.preserves.restrict_preimage hs.measurableSet
lemma inverse_map (hs : IsOpen S) : MeasurePreserving c.φ.symm (μ S) (μ (c.dom S)) :=
  MeasurePreserving.symm c.φ.toMeasurableEquiv (c.mapped hs)
lemma integral (hs : IsOpen S) (f : Field) :
    (∫ p in c.dom S, f (c.φ p)) = ∫ z in S, f z :=
  (c.mapped hs).integral_comp c.φ.measurableEmbedding f

lemma test_pull (h : testOn S ψ) : testOn (c.dom S) (ψ ∘ c.φ) :=
  ⟨h.1.comp c.direct,h.2.1.comp_homeomorph c.φ,
    (tsupport_comp_subset_preimage _ c.φ.continuous).trans (preimage_mono h.2.2)⟩
lemma test_push (h : testOn (c.dom S) ψ) : testOn S (ψ ∘ c.φ.symm) := by
  refine ⟨h.1.comp c.back,h.2.1.comp_homeomorph c.φ.symm,
    (tsupport_comp_subset_preimage _ c.φ.symm.continuous).trans ?_⟩
  intro p hp
  have he : c.φ (c.φ.symm p) ∈ S := h.2.2 hp
  simpa using he

lemma transfer_iff (hs : IsOpen S) (hu : L S u) (hv : L S v) (e : Pt) :
    W hs e u v ↔ ∀ η, testOn (c.dom S) η →
      (∫ p in c.dom S, v (c.φ p) * η p) =
      -(∫ p in c.dom S, u (c.φ p) * fderiv ℝ (η ∘ c.φ.symm) (c.φ p) e) := by
  rw [w_iff hs (loc hu) (loc hv)]
  constructor
  · intro h η hη
    have he := h _ (c.test_push hη)
    rw [← c.integral hs,← c.integral hs] at he
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using he
  intro h η hη
  have he := h _ (c.test_pull hη)
  rw [show (η ∘ c.φ) ∘ c.φ.symm = η from funext fun p => congrArg η (c.φ.apply_symm_apply p)] at he
  rw [← c.integral hs,← c.integral hs]
  exact he

lemma horizontal_iff (hs : IsOpen S) (hu : L S u) (hv : L S v) :
    W hs c.axes.e u v ↔ ∀ η, testOn (c.dom S) η →
      (∫ p in c.dom S, v (c.φ p) * η p) =
      -(∫ p in c.dom S, u (c.φ p) * (dx η p - c.a p * dy η p)) := by
  rw [c.transfer_iff hs hu hv]
  apply forall_congr'
  intro η
  apply forall_congr'
  intro hη
  simp only [c.push_e (hη.1.differentiable (by simp) _)]

lemma vertical_iff (hs : IsOpen S) (hu : L S u) (hv : L S v) :
    W hs c.axes.d u v ↔ W (c.opened hs) (0,1) (u ∘ c.φ) (v ∘ c.φ) := by
  rw [c.transfer_iff hs hu hv,w_iff (c.opened hs)
    (loc (hu.comp_measurePreserving (c.mapped hs))) (loc (hv.comp_measurePreserving (c.mapped hs)))]
  apply forall_congr'
  intro η
  apply forall_congr'
  intro hη
  simp only [Function.comp_apply,c.push_d (hη.1.differentiable (by simp) _),
    dy_eq (hη.1.differentiable (by simp) _)]

end Shear

end Tangential.Wall
