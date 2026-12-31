module
public import Proofs.GrowingLine.Scale

/-! Completeness after rescaling and recovery of a field from its sections. -/
@[expose] public noncomputable section
namespace Tangential.GrowingLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingAxis GrowingWeak GrowingODE

variable {c : Cells} {p q : Line} {f g : Field} {e : ℕ → Line}

lemma onto (hc : c.Lines) (hp : MemLp p 2) :
    ∃ r : Line, MemLp r 2 ∧ axis c r = p := by
  have hr := Real.sqrt_pos.mpr hc.v₀_pos
  have hm : MemLp (GrowingAxis.stretch (√c.v₀) p) 2 :=
    (memLp_two_iff_integrable_sq
      (hp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hr.ne'))).mpr
        ((integrable_comp_mul_left_iff _ hr.ne').mpr hp.integrable_sq)
  refine ⟨_,hm.mul_const (√(√c.v₀)),?_⟩
  ext s
  simp only [axis,GrowingAxis.stretch,mul_div_cancel₀ _ hr.ne',mul_div_cancel_right₀ _
    (Real.sqrt_pos.mpr hr).ne']

lemma total (hc : c.Lines)
    (h : ∀ u : Line, MemLp u 2 → (∀ i : ℕ, 1 ≤ i → (∫ s, u s * e i s) = 0) →
      u =ᵐ[volume] 0)
    (hp : MemLp p 2) (ho : ∀ i : ℕ, 1 ≤ i → coeff (axis c (e i)) p = 0) :
    p =ᵐ[volume] 0 := by
  obtain ⟨r,hr,rfl⟩ := onto hc hp
  have hh := h r hr (fun i hi => (coeff_scale hc _ _).symm.trans (ho i hi))
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    hc.unitScale_pos.ne').ae hh] with s hs
  rw [axis_eq]
  change (√(√c.v₀))⁻¹ * r (c.unitScale*s) = 0
  exact mul_eq_zero_of_right _ hs

lemma assemble (hf : OnStrips f) (hg : Continuous g)
    (he : ∀ᵐ z : ℝ, ∀ᵐ s : ℝ, f (s,z) = g (s,z)) : f =ᵐ[volume] g := by
  have hh (n : ℕ) : ∀ᵐ x : Pt, x ∈ band (n+1) → f x = g x := by
    rw [← ae_restrict_iff' (show MeasurableSet (band (n+1)) from
      measurableSet_lt continuous_snd.abs.measurable measurable_const)]
    let μ := volume.restrict (Ioo (-((n:ℝ)+1)) (n+1))
    rw [band_prod]
    have hv := hf (n+1) (by positivity)
    rw [band_prod] at hv
    have ha : AEStronglyMeasurable f (volume.prod μ) := hv.aestronglyMeasurable
    have hb : AEStronglyMeasurable (f-g) (volume.prod μ) := ha.sub hg.aestronglyMeasurable
    have hz : (∫⁻ x, ‖(f-g) x‖ₑ ∂volume.prod μ) = 0 := by
      rw [lintegral_prod_symm _ hb.eNorm]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_of_ae he] with z hz
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hz] with s hs
      simp [hs]
    have h0 := (lintegral_eq_zero_iff' hb.eNorm).mp hz
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)
  filter_upwards [ae_all_iff.mpr hh] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x.2|
  exact hx n (hn.trans (lt_add_one _))

lemma recover (hc : c.Lines)
    (h : ∀ u : Line, MemLp u 2 → (∀ i : ℕ, 1 ≤ i → (∫ s, u s * e i s) = 0) →
      u =ᵐ[volume] 0)
    (hm : ∀ i, 1 ≤ i → MemLp (axis c (e i)) 2)
    (h1 : coeff (axis c (e 1)) (axis c (e 1)) = 1)
    (ho : ∀ i, 1 < i → coeff (axis c (e i)) (axis c (e 1)) = 0)
    (hf : OnStrips f) (hc' : Continuous (axis c (e 1))) (hq : Continuous q)
    (he : moment f (axis c (e 1)) =ᵐ[volume] q)
    (hh : ∀ i, 1 < i → moment f (axis c (e i)) =ᵐ[volume] 0) :
    f =ᵐ[volume] tensor (axis c (e 1)) q := by
  have hd (i : ℕ) : ∀ᵐ z, 1 < i → moment f (axis c (e i)) z = 0 := by
    by_cases hi : 1 < i
    · exact (hh i hi).mono fun _ hz _ => hz
    exact Eventually.of_forall fun _ h' => (hi h').elim
  apply assemble hf ((hc'.comp continuous_fst).mul (hq.comp continuous_snd))
  filter_upwards [hf.slices,he,ae_all_iff.mpr hd] with z hz hq' hd'
  have hi := (hm 1 le_rfl).mul_const (q z)
  have hs := hz.sub hi
  have ha : (fun s => f (s,z) - axis c (e 1) s*q z) =ᵐ[volume] 0 := by
    apply total hc h hs
    intro i hi'
    have hA := hz.integrable_mul (hm i hi')
    have hB := hi.integrable_mul (hm i hi')
    unfold coeff
    change (∫ s, (f (s,z) - axis c (e 1) s*q z) * axis c (e i) s) = 0
    simp only [sub_mul]
    erw [integral_sub hA hB]
    have hC : (∫ s, axis c (e 1) s * q z * axis c (e i) s) =
        coeff (axis c (e i)) (axis c (e 1)) * q z := by
      unfold coeff
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    change moment f (axis c (e i)) z - _ = 0
    erw [hC]
    rcases hi'.eq_or_lt with rfl|hi'
    · rw [hq',h1,one_mul,sub_self]
    rw [hd' i hi',ho i hi',zero_mul,sub_self]
  exact ha.mono fun s hs => sub_eq_zero.mp hs

end Tangential.GrowingLine

