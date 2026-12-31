module
public import Proofs.IndexBlock.Scale

/-! The inverse change of variables transports compact negative families with their supports. -/
@[expose] public noncomputable section
namespace Tangential.IndexBlock
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild IndexDir IndexCut

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f W U Y V : Field} {i j m : ℕ} {C B T M K R l ε e z : ℝ} {χ ζ : Line}

def equiv (hr : 0 < r) (a : ℝ) : Pt ≃ₜ Pt where
  toFun := coords r a
  invFun := coords r⁻¹ (-(r⁻¹*a))
  left_inv := undo hr a
  right_inv := redo hr a
  continuous_toFun := (smooth_coords _ _).continuous
  continuous_invFun := (smooth_coords _ _).continuous

def push (r a : ℝ) := pull r⁻¹ (-(r⁻¹*a))

lemma push_test (hr : 0 < r) (a : ℝ) (hf : testOn (rect (R/r) b z) f) :
    testOn (rect R (r*b+a) (r*z+a)) (push r a f) := by
  refine ⟨hf.1.comp (smooth_coords ..),hf.2.1.comp_homeomorph (equiv hr a).symm,
    fun x hx => ?_⟩
  let y := coords r⁻¹ (-(r⁻¹*a)) x
  have hy : y ∈ tsupport f := by
    by_contra he
    have hu : f ∘ (equiv hr a).symm =ᶠ[𝓝 x] 0 := by
      filter_upwards [((equiv hr a).symm.continuous.continuousAt (x:=x)).eventually
        (notMem_tsupport_iff_eventuallyEq.mp he)] with w hw using hw
    exact (notMem_tsupport_iff_eventuallyEq.mpr hu) hx
  have h : coords r a y ∈ rect R (r*b+a) (r*z+a) := (in_rect hr).mpr (hf.2.2 hy)
  unfold y at h
  rwa [redo hr] at h

namespace Data

lemma lower_zoom {p : Data} (hr : 0 < r) (h : (p.zoom r a).Lower b z n) :
    p.Lower (r*b+a) (r*z+a) n := by
  obtain ⟨F,hF,hq⟩ := h
  refine ⟨(push r a).comp F,fun q => push_test hr a (hF q),fun q hne => ?_⟩
  have he : pull r a (push r a (F q)) = F q :=
    funext fun x => congrArg (F q) (undo hr a x)
  have hi : (p.zoom r a).E (p.zoom r a).hi (F q) =
      fun x => r^2 * p.E p.hi (push r a (F q)) (coords r a x) := by
    rw [← p.zoom_E,he]
    rfl
  have hu := integral hr a MeasurableSet.univ (p.E p.hi (push r a (F q)))
  rw [preimage_univ,Measure.restrict_univ] at hu
  specialize hq q hne
  rw [hi,hu] at hq
  exact hq

lemma upper_at {p : Data} (hr : 0 < r) (h : (p.zoom r a).Upper 0 z n) :
    p.Upper a (a+r*z) n := by
  simpa only [mul_zero,zero_add,add_comm (r*z)] using upper_zoom hr h

lemma lower_at {p : Data} (hr : 0 < r) (h : (p.zoom r a).Lower 0 z n) :
    p.Lower a (a+r*z) n := by
  simpa only [mul_zero,zero_add,add_comm (r*z)] using lower_zoom hr h

end Data

end Tangential.IndexBlock
