module
public import Proofs.Fourier.Complete

/-! L² slices and product modes. Arguments are made on representatives,
including when the test function is only measurable. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
variable {t : Option ℝ} {p q : Line} {v : Field}

lemma tensor_l2 (hp : MemLp p 2) (hq : MemLp q 2 (volume.restrict (spanZ t))) :
    L2Cell t (tensor p q) := by
  unfold L2Cell
  rw [measure_region]
  have hm : AEStronglyMeasurable (tensor p q) (volume.prod (volume.restrict (spanZ t))) :=
    hp.aestronglyMeasurable.comp_fst.mul hq.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  simpa only [tensor,mul_pow] using hp.integrable_sq.mul_prod hq.integrable_sq

lemma pair_tensor (t : Option ℝ) (p q r s : Line) :
    pair t (tensor p q) (tensor r s) =
      (∫ x, p x * r x) * ∫ y in spanZ t, q y * s y := by
  rw [pair,measure_region,← integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by unfold tensor; ring)

lemma slice_l2 (hv : L2Cell t v) :
    ∀ᵐ x : ℝ, MemLp (fun y => v (x,y)) 2 (volume.restrict (spanZ t)) := by
  unfold L2Cell at hv
  rw [measure_region] at hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_left,hv.integrable_sq.prod_right_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

lemma coeff_sq {μ : Measure ℝ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ)
    (hn : (∫ y, q y * q y ∂μ) = 1) :
    (∫ y, p y * q y ∂μ)^2 ≤ ∫ y, p y^2 ∂μ := by
  let a := ∫ y, p y * q y ∂μ
  have he : ∀ y, (p y - a * q y)^2 =
      p y^2 - 2*a*(p y*q y) + a^2*(q y*q y) := fun y => by ring
  have hz := integral_nonneg (μ := μ) (fun y => sq_nonneg (p y - a*q y))
  simp_rw [he] at hz
  have h1 : Integrable (fun y => 2*a*(p y*q y)) μ := (hp.integrable_mul hq).const_mul _
  have h2 : Integrable (fun y => a^2*(q y*q y)) μ := (hq.integrable_mul hq).const_mul _
  have h3 : Integrable (fun y => p y ^ 2 - 2*a*(p y*q y)) μ := hp.integrable_sq.sub h1
  rw [integral_add h3 h2,integral_sub hp.integrable_sq h1,
    integral_const_mul,integral_const_mul,hn] at hz
  unfold a at hz
  linarith

def projectionZ (t : Option ℝ) (v : Field) (q : Line) : Line :=
  fun x => ∫ y in spanZ t, v (x,y)*q y

lemma projectionZ_l2 (hv : L2Cell t v) (hq : MemLp q 2 (volume.restrict (spanZ t)))
    (hn : (∫ y in spanZ t, q y * q y) = 1) :
    MemLp (projectionZ t v q) 2 := by
  have hs := slice_l2 hv
  unfold L2Cell at hv
  rw [measure_region] at hv
  have hm : AEStronglyMeasurable (projectionZ t v q) volume :=
    (hv.aestronglyMeasurable.mul hq.aestronglyMeasurable.comp_snd).integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).mpr
    (hv.integrable_sq.integral_prod_left.mono' (hm.pow 2) ?_)
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact coeff_sq hx hq hn

lemma projectionZ_pair (hv : L2Cell t v) (hp : MemLp p 2)
    (hq : MemLp q 2 (volume.restrict (spanZ t))) :
    (∫ x, projectionZ t v q x * p x) = pair t v (tensor p q) := by
  have hi := hv.integrable_mul (tensor_l2 hp hq)
  rw [measure_region] at hi
  rw [pair,measure_region,integral_prod (fun x => v x * tensor p q x) hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [projectionZ,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  unfold tensor
  ring

lemma zero_of_slices (hv : L2Cell t v)
    (h : ∀ᵐ x : ℝ, (fun y => v (x,y)) =ᵐ[volume.restrict (spanZ t)] 0) :
    v =ᵐ[volume.restrict (region t)] 0 := by
  have hz : (∫ x in region t, v x^2) = 0 := by
    unfold L2Cell at hv
    rw [measure_region] at hv ⊢
    rw [integral_prod _ hv.integrable_sq]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with y hy
    exact sq_eq_zero_iff.mpr hy
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (v x))
    hv.integrable_sq).mp hz] with x hx
  exact sq_eq_zero_iff.mp hx

theorem tensor_complete {T : ℝ} (ht : 0 < T) {e : ℕ → Line} (he : ∀ i, MemLp (e i) 2)
    (hc : ∀ f : Line, MemLp f 2 → (∀ i, (∫ x, f x * e i x) = 0) → f =ᵐ[volume] 0)
    (hv : L2Cell (some T) v)
    (h : ∀ i j, pair (some T) v (tensor (e i) (Angle.q T j)) = 0) :
    v =ᵐ[volume.restrict (region (some T))] 0 := by
  have hz (j : ℤ) : projectionZ (some T) v (Angle.q T j) =ᵐ[volume] 0 := by
    have hn : (∫ y in spanZ (some T), Angle.q T j y * Angle.q T j y) = 1 := by
      simp [spanZ,Angle.inner ht]
    refine hc _ (projectionZ_l2 hv (Angle.l2 ht j) hn) (fun i => ?_)
    rw [projectionZ_pair hv (he i) (Angle.l2 ht j),h]
  apply zero_of_slices hv
  filter_upwards [ae_all_iff.mpr hz,slice_l2 hv] with x hx hi
  exact Angle.complete ht hi hx

end Tangential

