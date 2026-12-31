module
public import Proofs.DeformMove.Plane

/-! Dilation respects the full complex twist, including the derivative jets. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation

variable {c : Cells} {r L T β : ℝ} {v : CJet} {f : CField} {u : Jet}

def scaledC (r : ℝ) (f : CField) := f ∘ scale r
def zoomC (r : ℝ) (v : CJet) : CJet :=
  (scaledC r v.1,(r:ℂ) • scaledC r v.2.1,(r:ℂ) • scaledC r v.2.2)

lemma invC (hr : 0 < r) (v : CJet) : zoomC r (zoomC r⁻¹ v) = v := by
  ext <;> simp [zoomC,scaledC,scale,hr.ne']

def cSize (hr : 0 < r) : CJet ≃ₗ[ℂ] CJet where
  toFun := zoomC r
  invFun := zoomC r⁻¹
  left_inv v := by simpa only [inv_inv] using invC (inv_pos.mpr hr) v
  right_inv v := invC hr v
  map_add' v w := by ext <;> simp [zoomC,scaledC]
  map_smul' a v := by ext <;> simp [zoomC,scaledC,mul_left_comm]

lemma re_zoom (r : ℝ) (v : CJet) : reJet (zoomC r v) = zoom r (reJet v) := by
  ext <;> simp [reJet,splitJet,zoomC,scaledC,scale,zoom,dilate]
lemma im_zoom (r : ℝ) (v : CJet) : imJet (zoomC r v) = zoom r (imJet v) := by
  ext <;> simp [imJet,splitJet,zoomC,scaledC,scale,zoom,dilate]

lemma pre_slab (hr : 0 < r) (he : r*L = T) : scale r ⁻¹' slab T = slab L := by
  subst T
  ext p
  simp only [mem_preimage,slab,mem_ofPred_eq,mem_Ioo,scale,mul_pos_iff_of_pos_left hr,
    mul_lt_mul_iff_right₀ hr]

lemma zoom_confined (hr : 0 < r) (he : r*L = T) (h : Confined (slab T) u) :
    Confined (slab L) (zoom r u) := by
  rw [← pre_slab hr he]
  exact confined hr (Ends.slab_o _).measurableSet h

lemma scaled_twist (he : r*L = T) (hf : Twisted T β f) : Twisted L β (scaledC r f) := by
  intro s z
  simp only [scaledC,Function.comp_apply,scale,mul_add,he,hf _ _]

lemma zoom_domain (hr : 0 < r) (he : r*L = T) (h : TwistDomain T β v) :
    TwistDomain L β (zoomC r v) := by
  have hl := pos_of_mul_pos_right (he.symm ▸ h.1 : 0 < r*L) hr.le
  refine ⟨hl,scaled_twist he h.2.1,(scaled_twist he h.2.2.1).smul _,
    (scaled_twist he h.2.2.2.1).smul _,?_⟩
  rw [re_zoom,im_zoom]
  exact ⟨weak hr h.real.1,weak hr h.imag.1,
    zoom_confined hr he h.real.2,zoom_confined hr he h.imag.2⟩

lemma size_domain (hr : 0 < r) (he : r*L = T) :
    TwistDomain L β (cSize hr v) ↔ TwistDomain T β v := by
  refine ⟨fun h => ?_,zoom_domain hr he⟩
  have ht : TwistDomain T β ((cSize hr).symm (cSize hr v)) :=
    zoom_domain (inv_pos.mpr hr) (by rw [← he,inv_mul_cancel_left₀ hr.ne']) h
  rwa [LinearEquiv.symm_apply_apply] at ht

lemma zoom_mass (hr : 0 < r) (he : r*L = T) (v : CJet) :
    twistMass L (cSize hr v) = (r^2)⁻¹ * twistMass T v := by
  change twistMass L (zoomC r v) = _
  rw [twistMass,twistMass,re_zoom,im_zoom,← pre_slab hr he,mass hr (Ends.slab_o _).measurableSet,
    mass hr (Ends.slab_o _).measurableSet,mul_add]

lemma zoom_q (hc : c.Lines) (he : c.unitScale*L = T) (W : Field) (v : CJet) :
    twistQ L (fun p => potential c W p / 2) (cSize hc.unitScale_pos v) =
      twistQ T (c.U W) v := by
  have heq (u : Jet) : cellQ (some L) (fun p => potential c W p / 2) (zoom c.unitScale u) =
      cellQ (some T) (c.U W) u := by
    have hh := q hc W (Ends.slab_o T).measurableSet u
    rw [pre_slab hc.unitScale_pos he] at hh
    rw [cellQ,show (fun x => 2 * (potential c W x / 2)) = potential c W from
      funext fun x => mul_div_cancel₀ _ two_ne_zero]
    exact hh
  change twistQ L _ (zoomC c.unitScale v) = _
  rw [twistQ,re_zoom,im_zoom,heq,heq]
  rfl

lemma complex_size (hc : c.Lines) (he : c.unitScale*L = T) (Z W : Field) (η β : ℝ) :
    Change ((cSize hc.unitScale_pos).prodCongr (cSize hc.unitScale_pos))
      (twistD T β Z) (cMass T) (complexQ T (c.U W) η)
      (twistD L β (rescaled c Z)) (cMass L) (cQ c W L η) (c.unitScale^2)⁻¹ := by
  have hr := hc.unitScale_pos
  refine ⟨by positivity,fun v => ?_,fun v _ => zoom_mass hr he v.1,
    fun v _ => congrArg₂ (mean η) (zoom_q hc he W v.1) (zoom_q hc he W v.2)⟩
  refine and_congr (size_domain hr he) (and_congr (size_domain hr he) ?_)
  change ((reJet (zoomC c.unitScale v.2)).1 =ᵐ[volume] reflect _ (reJet (zoomC c.unitScale v.1)).1 ∧
    (imJet (zoomC c.unitScale v.2)).1 =ᵐ[volume] reflect _ (imJet (zoomC c.unitScale v.1)).1) ↔ _
  rw [re_zoom,re_zoom,im_zoom,im_zoom]
  exact and_congr (scale_link (Z:=Z) (f:=(reJet v.1).1) (g:=(reJet v.2).1) hc)
    (scale_link (Z:=Z) (f:=(imJet v.1).1) (g:=(imJet v.2).1) hc)

end Tangential.DeformMove

