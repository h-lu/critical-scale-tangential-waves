module
public import Proofs.GrowingCone.Unique
public import Proofs.Rigidity.Shift

/-! Gaussian observations are linear and continuous on the span of admissible solutions. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

variable {c : Cells} {w D U : Field} {ν : ℝ}

lemma scale_data (D : Field) (b z : ℝ) :
    sectionData (b • D) z = b • sectionData D z := by
  simp only [sectionData,dy_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,
    Prod.smul_mk]

namespace Solution
variable (h : Solution c w ν D)
include h

lemma scale (b : ℝ) : Solution c w ν (b • D) := by
  obtain ⟨C,hC,hb⟩ := h.field.2.2
  refine ⟨h.base,h.rate,⟨h.field.1.const_smul b,fun x => ?_,(|b|+1)*C,by positivity,
    fun x => ?_⟩,fun s z => by simp only [Pi.smul_apply,h.axial s z]⟩
  · have hh := h.field.2.1 x
    simp only [lap,Pi.add_apply,dx_smul,dy_smul,Pi.smul_apply,smul_eq_mul] at *
    linear_combination b*hh
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (lt_add_one _).le (hb x) (abs_nonneg _) (by positivity)

lemma sub (k : Solution c w ν U) : Solution c w ν (D-U) :=
  ⟨h.base,h.rate,h.field.sub k.field,fun s z => by simp only [Pi.sub_apply,h.axial s z,k.axial s z]⟩

lemma observed (k : Solution c w ν U) (b z : ℝ) :
    sectionData (D-b • U) z = sectionData D z - b • sectionData U z := by
  rw [observe_sub (h.reg 1) ((k.scale b).reg 1),scale_data]

lemma continuous : Continuous (sectionData D) := by
  have h1 := h.reg 1
  have h2 : Reg ν 1 (dy D) := (h.reg 2).2.2
  rw [show sectionData D = fun t => (observe D t,observe (dy D) t) from rfl]
  exact (continuous_iff_continuousAt.mpr (fun t => (observe_deriv h1 t).continuousAt)).prodMk
    (continuous_iff_continuousAt.mpr (fun t => (observe_deriv h2 t).continuousAt))

lemma recover (k : Solution c w ν U) (b z : ℝ)
    (he : sectionData D z = b • sectionData U z) : D = b • U := by
  apply sub_eq_zero.mp
  exact (h.sub (k.scale b)).unique (by rw [h.observed k b z,he,sub_self])

end Solution

end Tangential.GrowingCone

