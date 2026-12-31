module
public import Proofs.WholeGap.Original

/-! Dilation of distributional jets on the covering plane and on measurable subregions. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap

variable {r : ℝ} {v : Jet} {f : Field} {S : Set Pt}

def scale (r : ℝ) (p : Pt) := (r*p.1,r*p.2)
def home (hr : 0 < r) : Pt ≃ₜ Pt where
  toFun := scale r
  invFun := scale r⁻¹
  left_inv p := by simp [scale,hr.ne']
  right_inv p := by simp [scale,hr.ne']
  continuous_toFun := by unfold scale; fun_prop
  continuous_invFun := by unfold scale; fun_prop

lemma jacobian (hr : 0 < r) :
    Measure.map (scale r) volume = ENNReal.ofReal (r^2)⁻¹ • volume := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℝ) hr.ne'
  simp only [Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr),smul_eq_mul] at hm
  have hx : Measurable (fun x : ℝ => r*x) := by fun_prop
  change Measure.map (Prod.map (fun x : ℝ => r*x) (fun y : ℝ => r*y)) (volume.prod volume) =
    _ • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ hx hx,hm,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,← ENNReal.ofReal_mul (by positivity),sq,mul_inv]

lemma ae_scale (hr : 0 < r) : QuasiMeasurePreserving (scale r) volume volume :=
  ⟨(home hr).measurable.aemeasurable, by rw [jacobian hr]; exact Measure.smul_absolutelyContinuous⟩

lemma scaled_measure (hr : 0 < r) (hs : MeasurableSet S) :
    Measure.map (scale r) (volume.restrict (scale r ⁻¹' S)) =
      ENNReal.ofReal (r^2)⁻¹ • volume.restrict S := by
  rw [← Measure.restrict_map (show Measurable (scale r) from (home hr).measurable) hs,
    jacobian hr,Measure.restrict_smul]

lemma integral_scaled (hr : 0 < r) (hs : MeasurableSet S) (f : Field) :
    (∫ p in scale r ⁻¹' S, dilate f r p) = (r^2)⁻¹ * ∫ p in S, f p := by
  have he := (home hr).measurableEmbedding.integral_map (μ:=volume.restrict (scale r ⁻¹' S)) f
  change (∫ p, f p ∂Measure.map (scale r) _) = _ at he
  rw [scaled_measure hr hs,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul] at he
  exact he.symm

lemma dilate_back (hr : 0 < r) (f : Field) : dilate (dilate f r⁻¹) r = f := by
  ext p; simp [dilate,hr.ne']

lemma int_mul (hr : 0 < r) (f g : Field) :
    (∫ p, dilate f r p * g p) = (r^2)⁻¹ * ∫ p, f p * dilate g r⁻¹ p := by
  have h := integral_scaled hr MeasurableSet.univ (f * dilate g r⁻¹)
  rw [preimage_univ,Measure.restrict_univ,
    show dilate (f * dilate g r⁻¹) r = dilate f r * dilate (dilate g r⁻¹) r from rfl,
    dilate_back hr] at h
  exact h

def zoom (r : ℝ) : Jet →ₗ[ℝ] Jet where
  toFun u := (dilate u.1 r,r • dilate u.2.1 r,r • dilate u.2.2 r)
  map_add' u w := by ext <;> simp [dilate,mul_add]
  map_smul' a u := by ext <;> simp [dilate,mul_left_comm]

lemma zoom_back (hr : 0 < r) (v : Jet) : zoom r (zoom r⁻¹ v) = v := by
  ext <;> simp [zoom,dilate,hr.ne']

lemma loc_scaled (hr : 0 < r) (h : LocallyIntegrableOn f univ) :
    LocallyIntegrableOn (dilate f r) univ := by
  apply locallyIntegrableOn_univ.mpr
  change LocallyIntegrable (f ∘ (home hr)) volume
  rw [← locallyIntegrable_map_homeomorph,show (home hr : Pt → Pt) = scale r from rfl,jacobian hr]
  intro p
  obtain ⟨s,hs,hi⟩ := locallyIntegrableOn_univ.mp h p
  exact ⟨s,hs,by rw [IntegrableOn,Measure.restrict_smul]; exact hi.smul_measure ENNReal.ofReal_ne_top⟩

lemma weak (hr : 0 < r) (h : WeakJet univ v) : WeakJet univ (zoom r v) := by
  have hh (f : Field) (hf : LocallyIntegrableOn f univ) :
      LocallyIntegrableOn (r • dilate f r) univ := by
    apply locallyIntegrableOn_univ.mpr
    intro p
    obtain ⟨s,hs,hi⟩ := locallyIntegrableOn_univ.mp (loc_scaled hr hf) p
    exact ⟨s,hs,hi.const_mul r⟩
  refine ⟨loc_scaled hr h.1,hh _ h.2.1,hh _ h.2.2.1,fun φ hφ => ?_⟩
  have ht : testOn univ (dilate φ r⁻¹) :=
    ⟨smooth_dilate hφ.1 _,hφ.2.1.comp_homeomorph (home (inv_pos.mpr hr)),subset_univ _⟩
  obtain ⟨hx,hy⟩ := h.2.2.2 _ ht
  simp only [Measure.restrict_univ,dx_dilate (hφ.1.differentiable (by simp)),
    dy_dilate (hφ.1.differentiable (by simp)),Pi.smul_apply,smul_eq_mul,mul_left_comm _ r⁻¹,
    integral_const_mul] at hx hy
  simp only [zoom,LinearMap.coe_mk,AddHom.coe_mk,Measure.restrict_univ,Pi.smul_apply,smul_eq_mul,
    mul_assoc,integral_const_mul,int_mul hr,hx,hy,mul_neg]
  constructor <;> field_simp

end Tangential.WholeGap

