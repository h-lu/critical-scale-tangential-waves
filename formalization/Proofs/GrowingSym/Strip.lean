module
public import Proofs.GrowingPoint.Difference
public import Proofs.Data.Functional
public import Proofs.Wall.Weak

/-! Returning a classical difference field to the local form domain. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data

variable {ν : ℝ} {D : Field} {c : Cells} {W : Field}

lemma integrable (h : Control ν D) (T : ℝ) : IntegrableOn D (band T) := by
  obtain ⟨C,hC,hb⟩ := h.rate 1 one_pos
  let A := C*exp (|ν| * T)
  have hi : IntegrableOn (fun x : Pt => exp (-1*|x.1|)*A) (band T) := by
    unfold IntegrableOn
    rw [band_prod]
    exact (exp_abs_int one_pos).mul_prod (integrableOn_const (by simp))
  refine hi.mono' h.cont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (band T) from
    measurableSet_lt continuous_snd.abs.measurable measurable_const)] with x hx
  rw [Real.norm_eq_abs]
  refine (hb () x).trans ?_
  have hu := mul_le_mul (le_abs_self ν) (le_of_lt (show |x.2| < T from hx))
    (abs_nonneg _) (abs_nonneg _)
  rw [exp_add,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hC.le)
    (exp_pos _).le

lemma strips (h : Control ν D) : OnStrips D := by
  intro T _
  apply (memLp_two_iff_integrable_sq h.cont.aestronglyMeasurable).mpr
  simpa only [sq,Pi.mul_apply] using! integrable (h.mul h) T

lemma form (h : Reg ν 1 D) : localForm (jet D) := by
  have hv : Control ν D := Control.of_higher h
  have hx : Control ν (dx D) := Control.of_higher (n:=0) h.2.1
  have hy : Control ν (dy D) := Control.of_higher (n:=0) h.2.2
  intro T ht
  have ho : IsOpen (band T) := isOpen_lt continuous_snd.abs continuous_const
  refine ⟨Wall.smooth_weak ho ((h.base.1 ()).of_le (by simp)).contDiffOn,
    ⟨strips hv T ht,strips hx T ht,strips hy T ht⟩,?_⟩
  simpa only [sq,Pi.mul_apply,jet] using! integrable ((hv.mul hv).mul_bound NormalBound.abs_fst) T

end Tangential.GrowingSym

