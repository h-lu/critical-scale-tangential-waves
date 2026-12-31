module
public import Proofs.Weak.Multiplier

/-! Ground state transform as a pointwise square completion followed by
weak integration by parts on exactly the R2 form domain. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def squareFlux (A A' u u' : Field) := (A'*u+A*u')*u+(A*u)*u'
def correction (A B : Field) : Field := fun x => dx A x + dy B x + A x ^ 2 + B x ^ 2

variable {t : Option ℝ} {U A B : Field} {v : Jet}

lemma square_complete (U A B : Field) (v : Jet) (x : Pt) :
    (2*U x - correction A B x)*v.1 x ^ 2 +
      squareFlux A (dx A) v.1 v.2.1 x + squareFlux B (dy B) v.1 v.2.2 x ≤
      density U v x := by
  unfold squareFlux correction density
  simp only [Pi.add_apply,Pi.mul_apply]
  linarith only [sq_nonneg (v.2.1 x-A x*v.1 x),sq_nonneg (v.2.2 x-B x*v.1 x)]

lemma CellForm.ground (hv : CellForm t v) (hu : Matched U)
    (hx : Multiplier t (1,0) A (dx A)) (hy : Multiplier t (0,1) B (dy B))
    {F : Field} (hi : IntegrableOn F (region t))
    (hle : ∀ᵐ x ∂volume.restrict (region t), F x ≤ (2*U x-correction A B x)*v.1 x^2) :
    ∫ x in region t, F x ≤ cellQ t U v := by
  have h1 := hx.square hv.pair.1
  have h2 := hy.square hv.pair.2
  have h3 : (∫ x in region t, (F x + squareFlux A (dx A) v.1 v.2.1 x) +
      squareFlux B (dy B) v.1 v.2.2 x) ≤ cellQ t U v := by
    refine integral_mono_ae ((hi.add h1.derL1).add h2.derL1) (hv.int_density hu) ?_
    filter_upwards [hle] with x h
    exact (add_le_add_left (add_le_add_left h _) _).trans (square_complete _ _ _ _ _)
  have h4 : IntegrableOn (squareFlux A (dx A) v.1 v.2.1) (region t) := h1.derL1
  have h5 : IntegrableOn (squareFlux B (dy B) v.1 v.2.2) (region t) := h2.derL1
  have he : (∫ x in region t, squareFlux A (dx A) v.1 v.2.1 x) = 0 := h1.x_zero
  have he' : (∫ x in region t, squareFlux B (dy B) v.1 v.2.2 x) = 0 := h2.y_zero
  have h6 : IntegrableOn (fun x => F x + squareFlux A (dx A) v.1 v.2.1 x) (region t) := hi.add h4
  rwa [integral_add h6 h5,integral_add hi h4,he,he',add_zero,add_zero] at h3

end Tangential

