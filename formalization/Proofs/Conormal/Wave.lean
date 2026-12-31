module
public import Proofs.Conormal.Mean

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {c : Cells} {W f : Field} {a l r : ℝ} {v : Jet}

lemma Change.zero (h : Change c W (2*l) f a) (hv : StripTest (slab l) v)
    (hc : CrestConstraint W (slab l) v)
    (he : v.1 =ᵐ[volume.restrict (slab l)] r • physicalVariation W f a) :
    v.1 =ᵐ[volume.restrict (slab l)] 0 := by
  obtain ⟨g,hg,ho⟩ := hc
  have hi := (strip_of_cell h.base.pos (h.core.form h.base.wave.2.1)).2.1.1
  have h₁ := mean hv.2.1.1 hg
  have h₂ := mean (u:=f) hi (core_trace h.core l 0)
  have h₃ := SmallMean.z h.base.pos h.base.smooth
  have h₄ := (h₁.add (h₂.scale (-r))).add (h₃.scale (-(r*a)))
  have h₅ : r • (fun s => f (s,0)) - g =ᵐ[volume] 0 := by
    refine h₄.unique h.base.pos (((slice_sq h.core.decay 0).const_smul r).sub hg.1) ?_
    filter_upwards [he] with p hp
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,liftLine,hp,physicalVariation,smul_eq_mul]
    ring
  have h₆ : r * (∫ s, crestK W s * f (s,0)) = 0 := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ ho
    apply integral_congr_ae
    filter_upwards [h₅] with s hs
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,sub_eq_zero] at hs
    simp only [← hs]; ring
  rwa [(mul_eq_zero.mp h₆).resolve_right h.crest,zero_smul] at he

lemma wave_zero (hc : c.Planar) (hw : Wave c.upper W (2*l))
    (hv : StripTest (slab l) v) (h₀ : CrestConstraint W (slab l) v)
    (d : ℝ) (he : ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      StripPairing (c.U W) (slab l) v φ = d * ∫ s, kEnd W l s * φ (s,l)) :
    v.1 =ᵐ[volume.restrict (slab l)] 0 := by
  obtain ⟨f,a,h⟩ := response (facts hc hw)
  obtain ⟨r,hr⟩ := reduce h hv d he
  exact h.zero hv h₀ hr

end Tangential.Conormal
