module
public import Proofs.LiftGap.Whole

/-! The lifted inequality in the normalized variables of the growth statement. -/
@[expose] public noncomputable section
namespace Tangential.LiftGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation HalfGap Ends EvenGap WholeGap

variable {c : Cells} {W Z X f : Field} {r b d ε : ℝ} {v w : Jet}

lemma orth_scaled (hr : 0 < r) (hb : b ≠ 0)
    (ho : Orth univ (b • dilate X r) (dilate f r)) : Orth univ X f := by
  filter_upwards [(SmallGap.ae_mul (inv_pos.mpr hr)).ae ho] with z hz _
  specialize hz trivial
  have hi := Measure.integral_comp_mul_left (fun s => X (s,z)*f (s,z)) r
  simp only [abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hi
  simp only [dilate,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hr.ne',mul_assoc,
    integral_const_mul,hi] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hb)).resolve_left (inv_ne_zero hr.ne')

lemma move_scaled (hr : 0 < r) (h : Move (b • dilate X r) (zoom r v) (zoom r w)) : Move X v w := by
  obtain ⟨p,hp,he⟩ := h
  have hq : compactLine (fun z => b*p (r⁻¹*z)) :=
    ⟨contDiff_const.mul (hp.1.comp (contDiff_const.mul contDiff_id)),
      (hp.2.comp_smul (inv_ne_zero hr.ne')).mul_left (f:=fun _ => b)⟩
  refine ⟨_,hq,?_⟩
  ext x
  have hh := congrFun he (r⁻¹*x.1,r⁻¹*x.2)
  simp only [zoom,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    dilate,mul_inv_cancel_left₀ hr.ne',transverse,Prod.mk.eta] at hh ⊢
  rw [hh]
  ring

lemma translated (_hc : c.Lines) (hw : PositiveCell c.upper W) :
    dy (c.normalized W) = (c.v₀⁻¹ * c.unitScale) • dilate (dy W) c.unitScale := by
  rw [Cells.normalize_eq,dy_smul,dy_dilate (hw.1.1.differentiable (by decide)),smul_smul]

lemma scale_lift (hc : c.Lines) (hw : PositiveCell c.upper W) (h : Lift d (c.U W) (dy W))
    (hv : CellForm none v) (hg : CellForm none w)
    (ho : Orth univ (dy (c.normalized W)) v.1) (hm : Move (dy (c.normalized W)) v w) :
    d*c.unitScale^2 * sqMass univ v.1 ≤ frozenQ c W w := by
  have hr := hc.unitScale_pos
  let A := zoom c.unitScale⁻¹ v
  let B := zoom c.unitScale⁻¹ w
  have he : zoom c.unitScale A = v := zoom_back hr _
  have hf : zoom c.unitScale B = w := zoom_back hr _
  rw [← he,translated hc hw] at ho hm
  rw [← hf] at hm
  have hp := hc.v₀_pos
  have ht := h A B (zoom_plane (inv_pos.mpr hr) hv) (zoom_plane (inv_pos.mpr hr) hg)
    (orth_scaled hr (b:=c.v₀⁻¹*c.unitScale) (by positivity) ho) (move_scaled hr hm)
  have ha := mass hr MeasurableSet.univ A
  have hb := q hc W MeasurableSet.univ B
  rw [preimage_univ,he] at ha
  rw [preimage_univ,hf] at hb
  rw [frozenQ,hb,ha,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]
  exact ht

theorem lift_gap (hc : c.Planar) (hε : 0 < ε) :
    ∃ d > 0, ∀ W Z, PositiveCell c.upper W → Varies W → Direction c W Z →
      c.stress W 0 ≤ c.HStar-ε → ∀ v w, CellForm none v → CellForm none w →
      (∀ᵐ z : ℝ, proj Z v.1 z = 0) → Move (dy (c.normalized W)) v w →
      d * sqMass univ v.1 ≤ frozenQ c W w := by
  obtain ⟨d,hd,hg⟩ := unscaled hc hε
  have hr := hc.1.unitScale_pos
  refine ⟨d*c.unitScale^2,by positivity,fun W Z hw ht hz hs v w hv ha ho hm =>
    scale_lift hc.1 hw (hg W ((hc.1.matched_iff _).mpr (.inr hw)) ht hs) hv ha
      (orth_of_frame (hz.frame ht) (orth_of_proj ho)) hm⟩

end Tangential.LiftGap

