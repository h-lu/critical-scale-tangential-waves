module
public import Proofs.GrowingExclude.Lower
public import Proofs.Nodal.Axis

/-! One-sided exclusion and nonvanishing data for the full range of the deformation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingExclude
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingWeak GrowingODE GrowthWeight GrowthGap GrowthRate
open GrowingAxis

variable {c : Cells} {W R F : Field} {σ : Line} {η ν : ℝ} {v : Double}

lemma pulse (hc : c.Planar) {b : ℝ} (hb : b ≠ 0) (x : ℝ) (hν : first c < ν)
    (he : F = b • dy (c.normalized (shift c.Q x))) (hf : Transverse.Regular F)
    (hw : Controlled F (fun t => ν*t)) : False := by
  have hQ := (GrowthGap.pulse hc).1
  have hv := hc.1.v₀_pos
  have hr := hc.1.unitScale_pos
  let C := c.v₀⁻¹ * c.unitScale / √c.unitScale
  have hC : 0 < C := by unfold C; positivity
  have ha : dy (c.normalized (shift c.Q x)) = C • rescaled c (shift (dy c.Q) x) := by
    rw [LiftGap.translated hc.1 (hQ.shift x),dy_shift (hQ.1.1.differentiable (by decide)),
      rescaled,smul_smul,show C * √c.unitScale = c.v₀⁻¹*c.unitScale from
        div_mul_cancel₀ _ (sqrt_pos.mpr hr).ne']
  obtain ⟨B,hB,hl⟩ := pulse_lower hc x
  refine conflict hf hw (first_pos hc.1) hν (show 0 < |b| * C * B by positivity) ?_
  filter_upwards [hl] with t ht
  rw [he,ha,size_smul,size_smul,rescale_norm hc.1,abs_of_pos hC,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hC.le) (abs_nonneg _)

lemma rate_pos (hc : c.Planar) (hσ : Choice c σ) (hw : PositiveCell c.upper W)
    (hv : Varies W) (hr : Direction c W R) : 0 < σ (c.stress W 0) := by
  obtain ⟨X,A,x,hX,_,rfl,_⟩ := representative hc ((hc.1.matched_iff _).mpr (.inr hw)) hv hr
  exact hσ.pos _ (Ico_subset_Icc_self (hX.range hc x))

theorem exclude (hc : c.Planar) (hσ : Choice c σ)
    (hw : PositiveCell c.upper W) (hv : Varies W) (hr : Direction c W R)
    (hη : η ∈ Icc 0 1) (h : WeakZero c W R η v)
    (hg : Controlled v.1.1 (fun t => σ (c.stress W 0)*|t|))
    (k : Realizes (potential c W) R η v.1 F) :
    (∀ z, data R F η z ≠ 0) ∧ ¬ Controlled F (fun t => σ (c.stress W 0)*t) := by
  have a := translation hc.1 hw hv hr
  have hh := MovingTest.reduce h a.potential a.axis a.frame.unit
  have hn := h.2.2.2.1
  have hp := proportional hc.1 hw (hσ.allows _ _ hw hv hr) hη hh k a hg hn
  constructor
  · intro z hz
    obtain ⟨b,hb,hF⟩ := hp (zero_data hh k a hz)
    exact nonzero a hb η z (hF ▸ hz)
  intro hF
  have hν := rate_pos hc hσ hw hv hr
  obtain ⟨b,hb,he⟩ := hp (one_sided hh k a hη hν hF)
  have hf := Transverse.regular_realized hh k
  obtain ⟨X,A,x,hX,_,rfl,_⟩ := representative hc ((hc.1.matched_iff _).mpr (.inr hw)) hv hr
  rcases hX with rfl|⟨T,hT⟩
  · have hu : first c < σ (c.stress (shift c.Q x) 0) := by
      rw [hc.1.stress_shift (GrowthGap.pulse hc).1,hc.1.pulse_stress _ (GrowthGap.pulse hc)]
      exact hσ.upper.1
    exact pulse hc hb x hu he hf hF
  have hs := ((hc.1.normal_period (hT.2.2.1.shift x)).dy
    ((show SmoothRapid _ from (hc.1.normalized hw).higher hc.1).smooth.differentiable (by simp)))
  have he' : Period F (T*√c.v₀) := by
    rw [he]
    exact congrArg (b • ·) hs
  have hz := periodic he' (mul_pos hT.2.1 (sqrt_pos.mpr hc.1.v₀_pos)) hν hf hF
  exact hn (k.val.trans (EventuallyEq.of_eq hz))

end Tangential.GrowingExclude

