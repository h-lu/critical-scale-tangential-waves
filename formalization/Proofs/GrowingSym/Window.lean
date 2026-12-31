module
public import Proofs.GrowingSym.Strip

/-! Exponential bounds on sections imply the precise moving-window estimate. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data

variable {ν : ℝ} {D : Field}

lemma controlled (h : Reg ν 1 D) (hν : 0 ≤ ν) : Controlled D (fun t => ν*|t|) := by
  have hd := h.base.1 ()
  have hv : Control ν D := Control.of_higher h
  have hx := strips hv
  have hy := strips (Control.of_higher (n:=0) (f:=dy D) h.2.2)
  have hc : Continuous (size D) := (section_product hd hd hx hy hx hy).1.sqrt
  obtain ⟨C,hb⟩ := (hv.mul hv).growth
  let B := (|C|+1)*exp (ν+ν)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨√(2*B),by positivity,fun t => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [← size_window hx,mul_pow,sq_sqrt (by positivity)]
  have hi : (∫ z in Icc (t-1) (t+1), size D z ^ 2) ≤
      ∫ _z in Icc (t-1) (t+1), B*exp (ν*|t|)^2 := by
    refine setIntegral_mono_on ((hc.pow 2).integrableOn_Icc)
      continuous_const.integrableOn_Icc measurableSet_Icc fun z hz => ?_
    have hh : |z| ≤ |t|+1 := by
      have ha : |z-t| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
      linarith [abs_sub_abs_le_abs_sub z t]
    rw [size,sq_sqrt (show 0 ≤ sectionSq D z from integral_nonneg fun x => mul_self_nonneg _)]
    refine (hb z).trans ?_
    rw [show B = (|C|+1)*exp (ν+ν) from rfl,mul_assoc,← exp_nat_mul,← exp_add]
    exact mul_le_mul ((le_abs_self _).trans (lt_add_one _).le)
      (exp_le_exp.mpr (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hh hν]))
      (exp_pos _).le (by positivity)
  rw [setIntegral_const,Real.volume_real_Icc,show t+1-(t-1) = 2 by ring,
    max_eq_left (by norm_num),smul_eq_mul,← mul_assoc] at hi
  exact hi

end Tangential.GrowingSym

