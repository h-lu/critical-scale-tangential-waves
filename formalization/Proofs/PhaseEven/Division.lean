module
public import Proofs.PhaseSeries.Tail
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Smooth division by the first coordinate, locally at each point of the axis. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

def partial₁ (f : ℝ × E → ℝ) (x : ℝ × E) :=
  fderiv ℝ f x (1,0)

def quotient (f : ℝ × E → ℝ) (x : ℝ × E) :=
  if x.1 = 0 then partial₁ f x else (f x - f (0,x.2))/x.1

lemma div_identity (f : ℝ × E → ℝ) (t : ℝ) (p : E) :
    t*quotient f (t,p) = f (t,p) - f (0,p) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [quotient,ite_eq_right ht,mul_div_cancel₀ _ ht]

lemma partial_deriv (hf : DifferentiableAt ℝ f (t,p)) :
    HasDerivAt (fun a => f (a,p)) (partial₁ f (t,p)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t p))

lemma segment (h : ∀ a ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (a*t,p)) :
    quotient f (t,p) = ∫ a in Ioc (0:ℝ) 1, partial₁ f (a*t,p) := by
  by_cases ht : t = 0
  · simp [ht,quotient,Real.volume_real_Ioc]
  have hd (a) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => f (s*t,p)) (partial₁ f (a*t,p)*t) a := by
    simpa only [Function.comp_def,one_mul] using
      (partial_deriv ((h a ha).differentiableAt one_ne_zero)).comp a ((hasDerivAt_id' a).mul_const t)
  have hc : ContinuousOn (fun a => partial₁ f (a*t,p)*t) (Icc 0 1) := by
    intro a ha
    have he : ContinuousAt (fun s => (s*t,p)) a := by fun_prop
    exact ((((h a ha).continuousAt_fderiv one_ne_zero).comp (f:=fun s => (s*t,p)) he).clm_apply
      continuousAt_const |>.mul continuousAt_const).continuousWithinAt
  have hi : IntervalIntegrable (fun a => partial₁ f (a*t,p)*t) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun a ha => hd a (by rwa [uIcc_of_le zero_le_one] at ha))
    hi
  rw [intervalIntegral.integral_of_le zero_le_one,integral_mul_const,one_mul,zero_mul] at he
  rw [quotient,ite_eq_right ht,← he,mul_div_cancel_right₀ _ ht]

end Tangential.PhaseEven
