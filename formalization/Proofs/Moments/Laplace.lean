module
public import Proofs.Moments.Variable
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import Mathlib.Probability.Moments.MGFAnalytic

/-! Finite measure representation and the signed moment formula
at positive time. Tau Ceti provides the representation theorem. -/
@[expose] public noncomputable section
namespace Tangential.Moments
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ContDiff
variable {f : Line} {μ : Measure ℝ≥0} {t : ℝ}

def kernel (n : ℕ) (t : ℝ) (p : ℝ≥0) := (p:ℝ)^n * Real.exp (-(t*p))

lemma represent (h : EvenSmooth f) (hc : CompletelyMonotone f) :
    ∃ μ : Measure ℝ≥0, TauCeti.RepresentsLaplace μ (inTime f) := by
  apply (TauCeti.hausdorff_bernstein_widder _).mp
  rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
  refine ⟨(cont h).continuousOn,smooth h,fun n t ht => ?_⟩
  rw [signed h n ht]
  exact hc n _ (Real.sqrt_nonneg _)

lemma interior_exp (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (ht : 0 < t) :
    t ∈ interior (integrableExpSet (fun p : ℝ≥0 => -(p : ℝ)) μ) := by
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (lt_mem_nhds ht) ?_)
  intro x hx
  simpa only [integrableExpSet,mem_ofPred_eq,mul_neg] using
    TauCeti.integrable_exp_neg_mul μ (mem_Ioi.mp hx).le

lemma kernel_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (n : ℕ) (ht : 0 < t) :
    Integrable (kernel n t) μ := by
  have hh := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet (interior_exp μ ht) n
  simp only [abs_neg,NNReal.abs_eq,mul_neg] at hh
  exact hh

lemma positive_moment (h : EvenSmooth f) (hm : TauCeti.RepresentsLaplace μ (inTime f))
    (n : ℕ) (ht : 0 < t) :
    inTime (Gamma^[n] f) t = ∫ p, kernel n t p ∂μ := by
  let := hm.isFiniteMeasure
  have he : inTime f =ᶠ[𝓝 t] TauCeti.laplaceTransform μ :=
    (lt_mem_nhds ht : Ioi 0 ∈ 𝓝 t).mono (fun _ hx => hm.eq_laplaceTransform (mem_Ioi.mp hx).le)
  rw [← signed h n ht,he.iteratedDeriv_eq n,TauCeti.laplaceTransform_eq_mgf,
    iteratedDeriv_mgf (interior_exp μ ht) n,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [kernel,mul_neg,← mul_assoc,← mul_pow,neg_one_mul,neg_neg]

lemma kernel_nonneg (n : ℕ) (t : ℝ) (p : ℝ≥0) : 0 ≤ kernel n t p :=
  mul_nonneg (pow_nonneg p.coe_nonneg _) (Real.exp_pos _).le

end Tangential.Moments

