module
public import Proofs.WholeGap.Scale

/-! Uniform plane coercivity in the exact coordinates and section normalization of SpectralDeformation. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap
open Deformation

variable {c : Cells} {W Z F X f : Field} {v : Jet} {a : ℝ}

lemma orth_of_proj (ho : ∀ᵐ z : ℝ, proj Z f z = 0) : Orth univ Z f := by
  filter_upwards [ho] with z hz _
  simpa only [proj,mul_comm] using hz

lemma orth_of_frame (hf : Frame F Z) (ho : Orth univ Z f) : Orth univ F f := by
  filter_upwards [ho] with z hz _
  obtain ⟨t,he,_⟩ := hf.aligned z
  simp only [he,mul_assoc,integral_const_mul,hz trivial,mul_zero]

lemma orth_zoom (hc : c.Lines)
    (ho : ∀ᵐ z : ℝ, proj (rescaled c Z) (dilate f c.unitScale) z = 0) : Orth univ Z f := by
  have hr := hc.unitScale_pos
  apply orth_of_proj
  filter_upwards [(SmallGap.ae_mul (inv_pos.mpr hr)).ae ho] with z hz
  rw [projection hc,mul_inv_cancel_left₀ hr.ne'] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

lemma fixed_gap (hc : c.Planar) :
    ∃ d : ℝ, 0 < d ∧ ∀ W Z, Matched (c.U W) → Direction c W (rescaled c Z) →
      Whole d (c.U W) Z := by
  obtain ⟨a,ha,hl,hg⟩ := original hc
  refine ⟨min a c.v₀,lt_min ha hc.1.v₀_pos,fun W Z hu hz => ?_⟩
  have hinj {R : Field} (he : rescaled c Z = rescaled c R) : Z = R := by
    have hs := (smul_right_injective (Field) (Real.sqrt_pos.mpr hc.1.unitScale_pos).ne' he)
    have hd (g : Field) : dilate (dilate g c.unitScale) c.unitScale⁻¹ = g := by
      ext p; simp [dilate,hc.1.unitScale_pos.ne']
    rw [← hd Z,← hd R,hs]
  by_cases h0 : W = 0
  · subst W
    exact Whole.mono (fun v hv _ => upper hc.1 v hv) (min_le_right ..)
  by_cases h1 : W = liftLine c.w₀
  · subst W
    have he : unitLine c c.φ = rescaled c (liftLine c.φ) := by
      ext x
      simp only [unitLine,rescaled,Cells.unitScale,Real.sqrt_inv,Pi.smul_apply,smul_eq_mul,
        dilate,liftLine,div_eq_mul_inv]
      rw [mul_comm _ x.1,mul_comm]
    rw [hinj ((hz.2.2.2.2.2.1 rfl).trans he),c.U_w₀]
    exact hl.mono (min_le_left ..)
  obtain ⟨hf,r,hr⟩ := ((matched_unit hc hu).resolve_left h0).resolve_left h1
  rw [hinj (hz.unique (hr.direction hc.1 hf) hc hu)]
  exact fun v hv ho => (hg hu h0 h1).mono (min_le_left ..) v hv (orth_of_frame hr.toFrame ho)

lemma scaled_gap (hc : c.Lines) (hg : a * cellMass none v ≤ cellQ none (c.U W) v) :
    a * c.unitScale^2 * sqMass univ (zoom c.unitScale v).1 ≤ frozenQ c W (zoom c.unitScale v) := by
  have hm := mass hc.unitScale_pos MeasurableSet.univ v
  have hq := q hc W MeasurableSet.univ v
  rw [preimage_univ] at hm hq
  rw [frozenQ,hq,hm,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hc.unitScale_pos.ne')]
  exact hg

theorem orthogonal (hc : c.Planar) :
    ∃ a : ℝ, 0 < a ∧ ∀ W Z, Matched (c.U W) → Direction c W Z →
      ∀ v, CellForm none v → (∀ᵐ z : ℝ, proj Z v.1 z = 0) →
        a * sqMass univ v.1 ≤ frozenQ c W v := by
  obtain ⟨d,hd,hg⟩ := fixed_gap hc
  have hr := hc.1.unitScale_pos
  refine ⟨d*c.unitScale^2,by positivity,fun W Z hu hz v hv ho => ?_⟩
  let F := (√c.unitScale)⁻¹ • dilate Z c.unitScale⁻¹
  have he : Z = rescaled c F := by
    ext p
    simp only [F,rescaled,dilate,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ hr.ne',
      mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hr).ne']
  rw [he] at ho hz
  let u := zoom c.unitScale⁻¹ v
  have hv' : zoom c.unitScale u = v := zoom_back hr v
  rw [← hv'] at ho ⊢
  exact scaled_gap hc.1 (hg W F hu hz u (zoom_plane (inv_pos.mpr hr) hv) (orth_zoom hc.1 ho))

end Tangential.WholeGap

