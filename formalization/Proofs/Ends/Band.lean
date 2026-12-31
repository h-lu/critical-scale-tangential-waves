module
public import Proofs.Ends.Flux

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {e t l : ℝ} {u v : Field} {f : Line}

def band (S : Set Pt) (t e : ℝ) := {p ∈ S | |p.2-t| < e}
def layer (a b : ℝ) : Set Pt := univ ×ˢ Ioo a b
lemma layer_meas (a b : ℝ) :
    volume.restrict (layer a b) = (volume : Measure ℝ).prod (volume.restrict (Ioo a b)) := by
  change (Measure.prod volume volume).restrict _ = _
  rw [layer,← Measure.prod_restrict,Measure.restrict_univ]

lemma slab_layer (l : ℝ) : slab l = layer 0 l := by ext; simp [slab,layer]

lemma band_sub (S : Set Pt) (t e : ℝ) : band S t e ⊆ layer (t-e) (t+e) := by
  intro p hp
  obtain ⟨a,b⟩ := abs_lt.mp hp.2
  exact ⟨trivial,by constructor <;> linarith⟩

lemma lift_sq (hf : MemLp f 2) (a b : ℝ) :
    MemLp (liftLine f) 2 (volume.restrict (layer a b)) := by
  rw [layer_meas,show liftLine f = f ∘ Prod.fst from rfl]
  rw [memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioo a b) := integrableOn_const
    (by simp)
  simpa only [mul_one] using! hf.integrable_sq.mul_prod hi

lemma band_lift (hf : MemLp f 2) (S : Set Pt) (t e : ℝ) :
    MemLp (liftLine f) 2 (volume.restrict (band S t e)) :=
  (lift_sq hf _ _).mono_measure (Measure.restrict_mono (band_sub _ _ _) le_rfl)

lemma mass_layer (f : Line) (a b : ℝ) :
    sqMass (layer a b) (liftLine f) = (∫ s, f s ^ 2) * max (b-a) 0 := by
  rw [sqMass,layer_meas]
  simpa only [mul_one,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    using! (integral_prod_mul (μ:=volume) (ν:=volume.restrict (Ioo a b))
      (fun s => f s ^ 2) (fun _ => (1:ℝ)))

lemma mass_pos (S : Set Pt) (u : Field) : 0 ≤ sqMass S u :=
  integral_nonneg (fun _ => sq_nonneg _)

lemma band_bound (hS : MeasurableSet S) (he : 0 < e) (hf : MemLp f 2)
    (hu : MemLp u 2 (volume.restrict (band S t e)))
    (h : ∀ p ∈ band S t e, |u p| ≤ f p.1) :
    sqMass (band S t e) u / e ≤ 2 * (∫ s, f s ^ 2) := by
  have hm : MeasurableSet (band S t e) :=
    hS.inter (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const).measurableSet
  have h₁ : sqMass (band S t e) u ≤ sqMass (band S t e) (liftLine f) := by
    apply integral_mono_ae hu.integrable_sq (band_lift hf _ _ _).integrable_sq
    filter_upwards [ae_restrict_mem hm] with p hp
    simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) (h p hp) 2
  have h₂ : sqMass (band S t e) (liftLine f) ≤ sqMass (layer (t-e) (t+e)) (liftLine f) :=
    setIntegral_mono_set (lift_sq hf _ _).integrable_sq (Eventually.of_forall fun p => sq_nonneg _)
      (Eventually.of_forall (band_sub S t e))
  rw [mass_layer,max_eq_left (by linarith)] at h₂
  rw [div_le_iff₀ he]
  exact (h₁.trans h₂).trans_eq (by ring)

end Tangential.Ends
