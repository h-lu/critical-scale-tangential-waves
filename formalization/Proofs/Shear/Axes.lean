module
public import Proofs.Shear.Cut

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- Signed coordinate changes used to put a graph above its base. -/
structure Axes where
  rot : Pt ≃L[ℝ] Pt
  volume : MeasurePreserving rot MeasureTheory.volume MeasureTheory.volume
  dot : ∀ v w, dot2 (rot v) (rot w) = dot2 v w

namespace Axes
def standard : Axes :=
  ⟨ContinuousLinearEquiv.refl ℝ Pt,MeasurePreserving.id _,fun _ _ => rfl⟩
def swap : Axes :=
  ⟨ContinuousLinearEquiv.prodComm ℝ ℝ ℝ,Measure.measurePreserving_swap,fun _ _ => add_comm ..⟩
def flip (a : Axes) : Axes where
  rot := a.rot.trans (ContinuousLinearEquiv.neg ℝ)
  volume := (Measure.measurePreserving_neg _).comp a.volume
  dot := fun v w => by
    change dot2 (-a.rot v) (-a.rot w) = _
    rw [← a.dot v w]
    simp [dot2]

def e (a : Axes) := a.rot (1,0)
def d (a : Axes) := a.rot (0,1)

lemma choose {f : Field} {p : Pt} (hf : DifferentiableAt ℝ f p)
    (hp : 0 < mag (grad f p)) : ∃ a : Axes, fderiv ℝ f p a.d < 0 := by
  suffices ∃ a : Axes, fderiv ℝ f p a.d ≠ 0 by
    obtain ⟨a,h⟩ := this
    rcases h.lt_or_gt with h|h
    · exact ⟨a,h⟩
    exact ⟨a.flip,show fderiv ℝ f p (-a.d) < 0 by rw [map_neg]; exact neg_neg_of_pos h⟩
  by_contra! hn
  have hx : dx f p = 0 := (dx_eq hf).trans (hn swap)
  have hy : dy f p = 0 := (dy_eq hf).trans (hn standard)
  simp [mag,grad,dot2,hx,hy] at hp

variable (a : Axes)
lemma split (v : Pt) : a.rot v = v.1 • a.e + v.2 • a.d := by
  rw [e,d,← map_smul,← map_smul,← map_add]
  congr 1; ext <;> simp
lemma coord₁ (v : Pt) : (a.rot.symm v).1 = dot2 v a.e := by
  have h := a.dot (a.rot.symm v) (1,0)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  simpa [e,dot2] using h.symm
lemma coord₂ (v : Pt) : (a.rot.symm v).2 = dot2 v a.d := by
  have h := a.dot (a.rot.symm v) (0,1)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  simpa [d,dot2] using h.symm
lemma isometry (v w : Pt) : dot2 (a.rot.symm v) (a.rot.symm w) = dot2 v w := by
  simpa using (a.dot (a.rot.symm v) (a.rot.symm w)).symm
end Axes

end Tangential.Wall
