module
public import Proofs.Plane.Transform

/-! Fubini and integration of fluxes in the actual plane and on a lifted
cylinder. No integrability outside the chosen period is needed. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

def spanZ : Option ℝ → Set ℝ
  | none => univ
  | some T => Ioo 0 T

lemma region_prod (t : Option ℝ) : region t = univ ×ˢ spanZ t := by
  cases t <;> ext x <;> simp [region,slab,spanZ]

lemma region_meas (t : Option ℝ) : MeasurableSet (region t) := by
  rw [region_prod]
  cases t
  · exact MeasurableSet.univ.prod MeasurableSet.univ
  · exact MeasurableSet.univ.prod measurableSet_Ioo

lemma measure_region (t : Option ℝ) :
    volume.restrict (region t) = (volume : Measure ℝ).prod (volume.restrict (spanZ t)) := by
  rw [region_prod]
  change (volume.prod volume).restrict _ = _
  rw [← Measure.prod_restrict,Measure.restrict_univ]

variable {f g : Field} {t : Option ℝ} {T : ℝ}

lemma region_dx_zero (hd : Differentiable ℝ f)
    (hi : IntegrableOn f (region t)) (hi' : IntegrableOn (dx f) (region t)) :
    ∫ x in region t, dx f x = 0 := by
  unfold IntegrableOn at hi hi'
  rw [measure_region] at hi hi' ⊢
  rw [integral_prod_symm _ hi']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_left_ae,hi'.prod_left_ae] with z hz hz'
  exact integral_eq_zero_of_hasDerivAt_of_integrable (fun s => slice_x hd (s,z)) hz' hz

lemma region_dy_zero (hd : Differentiable ℝ f) (ha : Allowed t f)
    (hi : IntegrableOn f (region t)) (hi' : IntegrableOn (dy f) (region t)) :
    ∫ x in region t, dy f x = 0 := by
  unfold IntegrableOn at hi hi'
  rw [measure_region] at hi hi' ⊢
  rw [integral_prod _ hi']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hi.prod_right_ae,hi'.prod_right_ae] with s hs hs'
  cases t with
  | none =>
    simp only [spanZ,Measure.restrict_univ] at hs hs' ⊢
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun z => slice_y hd (s,z)) hs' hs
  | some T =>
    obtain ⟨ht,hp⟩ := ha
    change IntegrableOn (fun z => dy f (s,z)) (Ioo 0 T) at hs'
    have hh : IntervalIntegrable (fun z => dy f (s,z)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,integrableOn_Ioc_iff_integrableOn_Ioo]
      exact hs'
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => f (s,z)) (fun z _ => slice_y hd (s,z)) hh
    rw [intervalIntegral.integral_of_le ht.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
    have h0 : f (s,T) = f (s,0) := by simpa [shift] using congrFun hp (s,0)
    exact he.trans (sub_eq_zero.mpr h0)

lemma Period.mul (hf : Period f T) (hg : Period g T) : Period (f*g) T := by
  change Tangential.shift f T * Tangential.shift g T = f*g
  rw [show Tangential.shift f T = f from hf,show Tangential.shift g T = g from hg]

lemma Allowed.mul (hf : Allowed t f) (hg : Allowed t g) : Allowed t (f*g) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,hf.2.mul hg.2⟩

lemma Allowed.dy (hf : Allowed t f) (hd : Differentiable ℝ f) :
    Allowed t (Tangential.dy f) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,hf.2.dy hd⟩

lemma Allowed.dx (hf : Allowed t f) : Allowed t (Tangential.dx f) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,hf.2.dx⟩

lemma Allowed.sub_line (hf : Allowed t f) (V : Line) : Allowed t (liftLine V - f) := by
  cases t with
  | none => trivial
  | some T =>
    refine ⟨hf.1,?_⟩
    change liftLine V - shift f T = _
    rw [show shift f T = f from hf.2]

end Tangential

