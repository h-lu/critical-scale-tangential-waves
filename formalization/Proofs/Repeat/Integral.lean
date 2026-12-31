module
public import Proofs.Repeat.Tests

/-! Reduction of integrals to a half-period, including the limit
in the comparison with the smooth folds. -/
public noncomputable section
namespace Tangential.Repeat
open Filter Set MeasureTheory Rates
open scoped Topology
variable {L a b T : ℝ} {f g : Field} {F : ℕ → Field}

lemma belt_ae (a b : ℝ) :
    volume.restrict (belt a b) = volume.restrict ((Prod.snd : Field) ⁻¹' Ioo a b) := by
  have he : belt a b = univ ×ˢ Ioc a b := by ext; simp [belt]
  have hh : (Prod.snd : Field) ⁻¹' Ioo a b = univ ×ˢ Ioo a b := by ext; simp
  rw [he,hh]
  change (volume.prod volume).restrict _ = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

lemma double (hl : 0 < L) (hi : IntegrableOn f (slab L))
    (hs : ∀ s z, f (s,L-z) = f (s,z)) :
    (∫ x in slab L, f x) = 2 * ∫ x in slab (L/2), f x := by
  let e : Pt ≃ᵐ Pt := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft L)
  have he : MeasurePreserving e volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume L)
  have hp : e ⁻¹' slab (L/2) = (Prod.snd : Field) ⁻¹' Ioo (L/2) L := by
    ext p
    change (0 < L-p.2 ∧ L-p.2 < L/2) ↔ (L/2 < p.2 ∧ p.2 < L)
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hh := he.setIntegral_preimage_emb e.measurableEmbedding f (slab (L/2))
  rw [hp,← belt_ae,show (fun x => f (e x)) = f from funext fun p => hs p.1 p.2] at hh
  have hi : IntegrableOn f (belt 0 L) := by rwa [IntegrableOn,belt_open]
  rw [← belt_open,← belt_union (half_pos hl).le (half_le_self hl.le),
    setIntegral_union (belt_disjoint ..) (belt_meas ..)
      (hi.mono_set (fun _ h => ⟨h.1,h.2.trans (half_le_self hl.le)⟩))
      (hi.mono_set (fun _ h => ⟨(half_pos hl).trans h.1,h.2⟩)),
    hh,belt_open,two_mul]

lemma mirror (hp : Period f L) (he : EvenZ f) (s z : ℝ) : f (s,L-z) = f (s,z) := by
  rw [show L-z = -z+L by ring]
  exact (congrFun hp (s,-z)).trans (he s z)

lemma integral_limit (hr : Rapid F) (hc : ∀ n, Continuous (F n))
    (he : ∀ x ∈ slab L, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in slab L, F n x) atTop (𝓝 (∫ x in slab L, f x)) := by
  obtain ⟨C,_,hC⟩ := hr 1 one_pos
  let m : Field := fun p => Real.exp (-1 * |p.1|) * C
  have hi : IntegrableOn m (region (some L)) := by
    rw [IntegrableOn,measure_region]
    exact (exp_abs_int one_pos).mul_prod (Angle.localL1 continuous_const)
  refine tendsto_integral_of_dominated_convergence m (fun n => (hc n).aestronglyMeasurable)
    hi (fun n => ?_) ?_
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (hC n x).trans_eq (mul_comm ..)
  exact (ae_restrict_mem (region_meas (some L))).mono he

lemma norm_growth (hc : NormalBound f) : Growth (fun _ : ℕ => f) := by
  obtain ⟨r,hr,C,hC,h⟩ := hc.2
  exact ⟨r,hr,C,hC,fun _ => h ()⟩

lemma combo_limit (hl : 0 < L) (hf : Core T f) (hg : NormalBound g) :
    Tendsto (fun n => ∫ x in slab (L/2), pull L n f x * g x)
      atTop (𝓝 (∫ x in slab (L/2), f x * g x)) := by
  have hr : Rapid (fun n => pull L n f * g) := by
    have hh := (norm_growth hg).mul_rapid (rapid_pull hf L)
    simpa only [Pi.mul_def,mul_comm] using hh
  exact integral_limit hr (fun n => (pull_reg hf L n).continuous.mul hg.1)
    (fun x hx => (pull_tends hl hf x hx).mul_const _)

end Tangential.Repeat
