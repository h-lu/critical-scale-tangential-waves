module
public import Proofs.PhaseDecay.Factors
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Differentiation of compact normal integrals using continuous partial derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

lemma Base.normal_cont (h : Base U f) (hp : p ∈ U) : Continuous (f p) :=
  continuous_iff_continuousAt.mpr fun s =>
    (h.at_point hp s).comp (continuousAt_const.prodMk continuousAt_id)

variable [FiniteDimensional ℝ E]

def grad (f : E → Line) (z : E × ℝ) := fderiv ℝ (fun y => f y z.2) z.1

lemma Param.grad (h : Param U f) : ContinuousOn (PhaseDecay.grad f) (U ×ˢ univ) :=
  (contDiffOn_zero (𝕜:=ℝ)).mp (contDiffOn_clm_apply.mpr fun v =>
    contDiffOn_zero.mpr (h.next v).base.joint)

lemma Param.integral (h : Param U f) (hp : p ∈ U) (s t : ℝ) :
    HasFDerivAt (fun x => ∫ r in s..t, f x r)
      (∫ r in s..t, PhaseDecay.grad f (p,r)) p := by
  have aux (s t : ℝ) : HasFDerivAt (fun x => ∫ r in Ioc s t, f x r)
      (∫ r in Ioc s t, PhaseDecay.grad f (p,r)) p := by
    exact hasFDerivAt_integral_of_continuousOn_fderiv (F:=f)
      (h.opened.mem_nhds hp) (isCompact_Icc (a:=s) (b:=t)) measurableSet_Ioc
      measure_Ioc_lt_top.ne Ioc_subset_Icc_self
      (h.base.joint.mono (prod_mono_right (subset_univ _)))
      (fun r _ y hy => (h.base.diff hy r).differentiableWithinAt)
      (h.grad.mono (prod_mono_right (subset_univ _)))
  exact (aux s t).sub (aux t s)

lemma Param.step_integral (h : Param U f) (hp : p ∈ U) (s t : ℝ) (v : E) :
    fderiv ℝ (fun x => ∫ r in s..t, f x r) p v = ∫ r in s..t, step v f p r := by
  have hc : Continuous (fun r => PhaseDecay.grad f (p,r)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (h.grad.continuousAt ((h.opened.prod isOpen_univ).mem_nhds ⟨hp,mem_univ r⟩)).comp
        (continuousAt_const.prodMk continuousAt_id)
  rw [(h.integral hp s t).fderiv,ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..)]
  rfl

lemma Param.integral_smooth (h : Param U f) (s t : ℝ) :
    ContDiffOn ℝ ∞ (fun x => ∫ r in s..t, f x r) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (h.integral hx s t).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen h.opened,contDiffOn_clm_apply]
    exact ⟨fun x hx => (h.integral hx s t).differentiableAt.differentiableWithinAt,
      by simp,fun v => (ih (h.next v)).congr fun _ hx => h.step_integral hx s t v⟩

end Tangential.PhaseDecay
