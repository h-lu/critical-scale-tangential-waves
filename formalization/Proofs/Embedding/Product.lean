module
public import Proofs.Embedding.Norm

/-! A product estimate on the plane and on the cylinder. Applying it
to a square gives the two-dimensional fourth-power inequality. -/
public noncomputable section
namespace Tangential.StripTrace
open MeasureTheory Set Filter
open scoped ContDiff
variable {t : Option ℝ} {f : Field}

lemma product (hd : Differentiable ℝ f) (ha : Allowed t f)
    (hi : IntegrableOn f (region t)) (hx : IntegrableOn (dx f) (region t))
    (hy : IntegrableOn (dy f) (region t)) :
    L2Cell t f ∧ massNorm t f ^ 2 ≤ cap t f * (mass t f + mass t (dx f)) := by
  let μ : Measure ℝ := volume.restrict (spanZ t)
  let A : Line := fun s => (length t)⁻¹ * (∫ y, |f (s,y)| ∂μ) + ∫ y, |dy f (s,y)| ∂μ
  let B : Line := fun y => (∫ s, |f (s,y)|) + ∫ s, |dx f (s,y)|
  unfold IntegrableOn at hi hx hy
  rw [measure_region] at hi hx hy
  have hiA : Integrable A := (hi.abs.integral_prod_left.const_mul _).add hy.abs.integral_prod_left
  have hiB : Integrable B μ := hi.abs.integral_prod_right.add hx.abs.integral_prod_right
  have hA : ∀ᵐ s : ℝ, ∀ z, |f (s,z)| ≤ A s := by
    filter_upwards [hi.prod_right_ae,hy.prod_right_ae] with s hs ht
    refine point (t := t) (f := fun y => f (s,y)) (g := fun y => dy f (s,y))
      (fun y => slice_y hd (s,y)) hs ht ?_
    rintro T rfl
    exact ⟨ha.1,ha.2.fiber _⟩
  have hB : ∀ᵐ z : ℝ ∂μ, ∀ s, |f (s,z)| ≤ B z := by
    filter_upwards [hi.prod_left_ae,hx.prod_left_ae] with z hz hk
    intro s
    have he := point (t := none) (f := fun s => f (s,z)) (g := fun s => dx f (s,z))
      (fun x => slice_x hd (x,z)) hz.integrableOn hk.integrableOn (by simp) s
    simpa only [length,spanZ,inv_one,one_mul,Measure.restrict_univ] using he
  have ht : ∀ᵐ x ∂volume.prod μ, f x ^ 2 ≤ A x.1 * B x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,
      Measure.quasiMeasurePreserving_snd.ae hB] with x hs hz
    rw [← sq_abs,sq]
    exact mul_le_mul (hs x.2) (hz x.1) (abs_nonneg _) ((abs_nonneg _).trans (hs x.2))
  have hf : Integrable (fun x => f x ^ 2) (volume.prod μ) :=
    (hiA.mul_prod hiB).mono' (hd.continuous.pow 2).aestronglyMeasurable (ht.mono fun x h =>
      (Real.norm_of_nonneg (sq_nonneg (f x))).trans_le h)
  refine ⟨(memLp_two_iff_integrable_sq hd.continuous.aestronglyMeasurable).mpr
    (by rw [measure_region]; exact hf),?_⟩
  have he := integral_mono_ae hf (hiA.mul_prod hiB) ht
  rw [integral_prod_mul] at he
  have heA : (∫ s, A s) = cap t f := by
    unfold cap mass A
    rw [measure_region,integral_prod _ hi.abs,integral_prod _ hy.abs,
      integral_add (hi.abs.integral_prod_left.const_mul _) hy.abs.integral_prod_left,integral_const_mul]
  have heB : (∫ z, B z ∂μ) = mass t f + mass t (dx f) := by
    unfold mass B
    rw [measure_region,integral_prod_symm _ hi.abs,integral_prod_symm _ hx.abs,
      integral_add hi.abs.integral_prod_right hx.abs.integral_prod_right]
  rw [massNorm_sq,pair_self,sqMass,measure_region,← heA,← heB]
  exact he

end Tangential.StripTrace

