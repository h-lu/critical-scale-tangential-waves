module
/- Adapted from h-lu/stlc3-switching-complexity 9eed62edaeeb9de03ee0e93e5970fe35180b5a55,
formal/LowInverse.lean. Only analytic evaluation, analytic inversion and
the triangular equivalence are retained. No paper-specific import. -/
/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted here from STLC3 (AnalyticInverse, Implicit).
Only general analytic lemmas are retained. Imports and namespace changed.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace Switching.Low

section Analytic

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma analytic_eval {f : H → E →L[ℝ] G} {g : H → E} {x : H}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y (g y)) x :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] G)).analyticAt_bilinear _).comp (hf.prod hg)

lemma analytic_fst (x : E × G) : AnalyticAt ℝ Prod.fst x :=
  (ContinuousLinearMap.fst ℝ E G).analyticAt x

lemma analytic_snd (x : E × G) : AnalyticAt ℝ Prod.snd x :=
  (ContinuousLinearMap.snd ℝ E G).analyticAt x

/-- The analytic inverse theorem with a specified derivative, in Banach spaces. -/
theorem analytic_inverse [CompleteSpace E] {f : E → G} {x : E} {D : E ≃L[ℝ] G}
    (hf : AnalyticAt ℝ f x) (hd : HasFDerivAt f D.toContinuousLinearMap x) :
    ∃ g : G → E, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ z in 𝓝 x, g (f z) = z) := by
  have hs := hf.hasStrictFDerivAt
  rw [hd.fderiv] at hs
  let R := hs.toOpenPartialHomeomorph f
  have hR : x ∈ R.source := hs.mem_toOpenPartialHomeomorph_source
  have hS : f x ∈ R.target := R.map_source hR
  refine ⟨R.symm, ?_, R.left_inv hR, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hf
    have he : p 1 = (continuousMultilinearCurryFin1 ℝ E G).symm D.toContinuousLinearMap := by
      exact (continuousMultilinearCurryFin1 ℝ E G).eq_symm_apply.mpr (hp.hasFDerivAt.unique hd)
    exact (R.hasFPowerSeriesAt_symm hR hp he).analyticAt
  · filter_upwards [R.open_target.mem_nhds hS] with y hy
    exact R.right_inv hy
  · filter_upwards [R.open_source.mem_nhds hR] with z hz
    exact R.left_inv hz

end Analytic

section
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

def triangular (L : E × H →L[ℝ] H) (h : ∀ y, L (0,y) = y) :
    (E × H) ≃L[ℝ] (E × H) := by
  have he (x : E) (y : H) : L (x,y) = L (x,0) + y := by
    simpa [h] using L.map_add (x,0) (0,y)
  exact
    { toFun := fun p => (p.1,L p)
      invFun := fun p => (p.1,p.2 - L (p.1,0))
      map_add' := fun x y => Prod.ext rfl (map_add _ _ _)
      map_smul' := fun c x => Prod.ext rfl (map_smul _ _ _)
      left_inv := by rintro ⟨x,y⟩; simp [he x y]
      right_inv := by rintro ⟨x,y⟩; dsimp; rw [he, add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end

end Switching.Low
