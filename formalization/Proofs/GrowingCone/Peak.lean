module
public import Proofs.GrowingCone.Algebra

/-! Application of the cone inequalities to all translated solutions at a stationary section. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

variable {c : Cells} {w D U : Field} {ν z : ℝ}

lemma flux_sub (h : Solution c w ν D) (k : Solution c w ν U)
    (hz : ∀ s, U (s,z) = 0) (b : ℝ) :
    flux (D-b • U) z = flux D z - b*proj (dy U) D z := by
  have hx := (Control.of_higher (h.reg 1)).slice z
  have hv : RapidLine (row (dy D) z) :=
    (Control.of_higher (n:=0) (h.reg 1).2.2).slice _
  have hu : RapidLine (row (dy U) z) :=
    (Control.of_higher (n:=0) (k.reg 1).2.2).slice _
  have ht : Differentiable ℝ (b • U) := ((k.scale b).reg 1).diff ()
  simp only [flux,dy_sub ((h.reg 1).diff ()) ht,dy_smul,dot,row,proj,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz,mul_zero,sub_zero,sub_mul,mul_assoc]
  erw [integral_sub (hv.times hx) ((hu.times hx).const_mul b),integral_const_mul]
  simp only [row,mul_comm (dy U _)]

lemma observe_zero (hz : ∀ s, U (s,z) = 0) : observe U z = 0 := by
  simp [observe,dot,row,hz]

lemma peak (h : Solution c w ν D) (k : Solution c w ν U) (hz : ∀ s, U (s,z) = 0)
    (hB : observe (dy U) z ≠ 0) (hJ : proj (dy U) D z ≠ 0) :
    0 < proj (dy U) D z * (observe (dy U) z * observe D z) := by
  have ho (b : ℝ) : observe (D-b • U) z = observe D z ∧
      observe (dy (D-b • U)) z = observe (dy D) z - b*observe (dy U) z := by
    have hi := h.observed k b z
    rw [data_eq,data_eq,data_eq,observe_zero hz] at hi
    simpa using hi
  apply direction (L:=flux D z) (G:=observe (dy D) z) hB hJ
  · intro b
    rw [← flux_sub h k hz,← (ho b).1,← (ho b).2]
    exact plus (h.sub (k.scale b)) z
  intro b
  rw [← flux_sub h k hz,← (ho b).1,← (ho b).2]
  exact minus (h.sub (k.scale b)) z

end Tangential.GrowingCone

