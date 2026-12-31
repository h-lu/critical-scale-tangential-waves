module
public import Proofs.Shear.Tests

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Shear
variable (c : Shear) {S : Set Pt} {u v w ψ : Field}

lemma test_coeff (h : testOn S ψ) : testOn S ((c.a : Field)*ψ) :=
  ⟨c.coeff.mul h.1,h.2.1.mul_left,tsupport_mul_subset_right.trans h.2.2⟩

lemma y_coeff (ψ : Field) (p : Pt) : dy ((c.a : Field) * ψ) p = c.a p * dy ψ p :=
  by
    change deriv (fun t => c.a p * ψ (p.1,t)) p.2 = _
    exact deriv_const_mul_field (c.a p)

lemma shear_iff (hs : IsOpen S) (hu : L S u) (hv : L S v) (hw : L S w)
    (hy : W hs (0,1) u w) :
    (∀ η, testOn S η → (∫ p in S, v p * η p) =
      -(∫ p in S, u p * (dx η p - c.a p * dy η p))) ↔
      W hs (1,0) u (v+(c.a : Field)*w) := by
  rw [w_iff hs (loc hu) (loc (hv.add (prodL c.a hw)))]
  apply forall_congr'
  intro η
  apply forall_congr'
  intro h
  let φ : Test S := ⟨η,h⟩
  have hi : (∫ p in S, c.a p*w p*η p) = -(∫ p in S, u p*(c.a p*dy η p)) := by
    simpa only [y_coeff,Pi.mul_apply,mul_assoc,mul_left_comm] using
      Flat.ibp_y hy (c.test_coeff h)
  simp only [Pi.add_apply,Pi.mul_apply,add_mul,mul_sub,← dx_eq (h.1.differentiable (by simp) _)]
  have h₁ := hu.integrable_mul (testX φ)
  have h₂ := hu.integrable_mul (prodL c.a (testY φ))
  have h₃ := hv.integrable_mul (testL φ)
  have h₄ := (prodL c.a hw).integrable_mul (testL φ)
  change Integrable (fun p => u p*dx η p) (μ S) at h₁
  change Integrable (fun p => u p*(c.a p*dy η p)) (μ S) at h₂
  change Integrable (fun p => v p*η p) (μ S) at h₃
  change Integrable (fun p => c.a p*w p*η p) (μ S) at h₄
  rw [integral_sub h₁ h₂,integral_add h₃ h₄,hi]
  constructor <;> intro he <;> linarith

def lifted (u v w : Field) : Jet :=
  (u ∘ c.φ, v ∘ c.φ + (c.a : Field)*(w ∘ c.φ), w ∘ c.φ)

lemma lift_iff (hs : IsOpen S) (hu : L S u) (hv : L S v) (hw : L S w) :
    (W hs c.axes.e u v ∧ W hs c.axes.d u w) ↔ HOne (c.dom S) (c.lifted u v w) := by
  have h₁ := hu.comp_measurePreserving (c.mapped hs)
  have h₂ := hv.comp_measurePreserving (c.mapped hs)
  have h₃ := hw.comp_measurePreserving (c.mapped hs)
  have hL : SquareJet (c.dom S) (c.lifted u v w) := ⟨h₁,h₂.add (prodL c.a h₃),h₃⟩
  rw [c.horizontal_iff hs hu hv,c.vertical_iff hs hu hw,HOne,weak_iff (c.opened hs),and_iff_left hL]
  exact and_congr_left fun h => c.shear_iff (c.opened hs) h₁ h₂ h₃ h

end Shear

end Tangential.Wall
