module
public import Proofs.WholeGap.Dilation

/-! Exact mass, form, projection and reflection identities in normalized units. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap
open Deformation

variable {c : Cells} {r : ℝ} {v : Jet} {f : Field} {S : Set Pt}

lemma confined (hr : 0 < r) (hs : MeasurableSet S) (h : Confined S v) :
    Confined (scale r ⁻¹' S) (zoom r v) := by
  have hl (f : Field) (hf : Wall.L S f) : Wall.L (scale r ⁻¹' S) (dilate f r) := by
    apply (show MeasurableEmbedding (scale r) from (home hr).measurableEmbedding).memLp_map_measure_iff.mp
    rw [scaled_measure hr hs]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨⟨hl _ h.1.1,(hl _ h.1.2.1).const_smul r,(hl _ h.1.2.2).const_smul r⟩,?_⟩
  have hi : Integrable (fun p => |p.1| * v.1 p ^ 2)
      (Measure.map (scale r) (volume.restrict (scale r ⁻¹' S))) := by
    rw [scaled_measure hr hs]
    exact h.2.smul_measure ENNReal.ofReal_ne_top
  have ht := (hi.comp_measurable (show Measurable (scale r) from (home hr).measurable))
  have he : (fun p => r⁻¹ * ((fun x : Pt => |x.1| * v.1 x ^ 2) ∘ scale r) p) =
      (fun p => |p.1| * (zoom r v).1 p ^ 2) := by
    ext p
    simp only [Function.comp_apply,scale,abs_mul,abs_of_pos hr,mul_assoc,
      inv_mul_cancel_left₀ hr.ne']
    rfl
  rw [← he]
  exact ht.const_mul _

lemma zoom_plane (hr : 0 < r) (hv : CellForm none v) : CellForm none (zoom r v) :=
  ⟨weak hr hv.1,confined hr MeasurableSet.univ hv.2.1,trivial⟩

lemma mass (hr : 0 < r) (hs : MeasurableSet S) (v : Jet) :
    sqMass (scale r ⁻¹' S) (zoom r v).1 = (r^2)⁻¹ * sqMass S v.1 := by
  unfold sqMass
  rw [show (fun p => (zoom r v).1 p ^ 2) = dilate (fun p => v.1 p ^ 2) r by ext; rfl]
  exact integral_scaled hr hs _

lemma potential_value (hc : c.Lines) (W : Field) (p : Pt) :
    potential c W p = c.unitScale^2 * (2*c.U W (scale c.unitScale p)) := by
  rw [potential,Cells.V_scale,Cells.normalize_eq,hc.unitScale_sq]
  simp only [scaleLine,Pi.smul_apply,smul_eq_mul,dilate,Cells.U,Pi.sub_apply,liftLine,scale]
  ring

lemma q (hc : c.Lines) (W : Field) (hs : MeasurableSet S) (v : Jet) :
    form (scale c.unitScale ⁻¹' S) 1 (potential c W) (zoom c.unitScale v) =
      Q S (c.U W) v := by
  have hr := hc.unitScale_pos
  have he (p : Pt) : 1 * ((zoom c.unitScale v).2.1 p ^ 2 + (zoom c.unitScale v).2.2 p ^ 2) +
      potential c W p * (zoom c.unitScale v).1 p ^ 2 =
      c.unitScale^2 * dilate (density (c.U W) v) c.unitScale p := by
    simp only [potential_value hc,zoom,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
      density,dilate,scale]
    ring
  unfold form
  simp_rw [he]
  rw [integral_const_mul,integral_scaled hr hs,mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  rfl

lemma projection (hc : c.Lines) (Z f : Field) (z : ℝ) :
    proj (rescaled c Z) (dilate f c.unitScale) z =
      (√c.unitScale * c.unitScale⁻¹) * proj Z f (c.unitScale*z) := by
  let g := fun s => f (s,c.unitScale*z)*Z (s,c.unitScale*z)
  have he (s) : dilate f c.unitScale (s,z) * rescaled c Z (s,z) =
      √c.unitScale * g (c.unitScale*s) := mul_left_comm _ _ _
  have hj := Measure.integral_comp_mul_left g c.unitScale
  simp only [proj,he,integral_const_mul,hj,abs_of_pos (inv_pos.mpr hc.unitScale_pos),smul_eq_mul,mul_assoc,g]

lemma reflection (hc : c.Lines) (Z f : Field) :
    reflect (rescaled c Z) (dilate f c.unitScale) = dilate (reflect Z f) c.unitScale := by
  ext p
  rw [reflect,projection hc]
  have hr := hc.unitScale_pos
  simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,reflect]
  have he : √c.unitScale * c.unitScale⁻¹ * √c.unitScale = 1 := by
    rw [mul_right_comm,← sq,Real.sq_sqrt hr.le,mul_inv_cancel₀ hr.ne']
  linear_combination 2 * proj Z f (c.unitScale*p.2) * Z (c.unitScale*p.1,c.unitScale*p.2) * he

end Tangential.WholeGap

