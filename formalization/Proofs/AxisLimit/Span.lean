module
public import Proofs.AxisLimit.Trace

/-! Control of the moving axis by an arbitrary smooth generator, including a divided generator. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

structure Axis (g R : Field) : Prop where
  good : Good g
  axis : Good R
  pos : ∀ p, 0 < R p
  unit : ∀ z, proj R R z = 1
  spans : Spans g R

namespace Axis

variable {g R : Field}

lemma coord (h : Axis g R) (x : Pt) : g x = proj R g x.2 * R x := by
  obtain ⟨a,ha⟩ := h.spans x.2
  have he : proj R g x.2 = a := by
    unfold proj
    simp only [ha,mul_assoc,integral_const_mul]
    exact (congrArg (a*·) (h.unit x.2)).trans (mul_one _)
  rw [he]
  exact ha x.1

lemma slope (h : Axis g R) (x : Pt) :
    dy g x = deriv (proj R g) x.2 * R x + proj R g x.2 * dy R x := by
  have hd : Differentiable ℝ (transverse (proj R g)) :=
    ((h.axis.projected h.good).comp contDiff_snd).differentiable (by simp)
  have he : g = transverse (proj R g)*R := funext h.coord
  conv_lhs => rw [he,dy_mul hd h.axis.diff,dy_transverse]
  rfl

lemma length (h : Axis g R) (z : ℝ) : size g z = |proj R g z| := by
  have he (s : ℝ) : g (s,z)^2 = (proj R g z)^2 * R (s,z)^2 := by
    rw [h.coord (s,z),mul_pow]
  apply (sq_eq_sq₀ (size_nonneg _ _) (abs_nonneg _)).mp
  rw [size_sq,sq_abs]
  simp only [he,integral_const_mul,← size_sq,size_unit h.unit,one_pow,mul_one]

lemma abs_eq (h : Axis g R) (s : ℝ) (z : ℝ) : |g (s,z)| = size g z * R (s,z) := by
  rw [h.length,h.coord (s,z),abs_mul,abs_of_pos (h.pos _)]

lemma normal (h : Axis g R) (r z : ℝ) :
    size g z * size (dy R) z ≤ size (dy g-r • g) z := by
  have hi := h.axis.slice z
  have hj := h.axis.y.slice z
  have hh := proj_bound (f:=dy R) (g:=dy g-r • g) hj
    ((h.good.y.slice z).sub ((h.good.slice z).const_smul r))
  let a := proj R g z
  let b := deriv (proj R g) z - r*a
  have he : proj (dy R) (dy g-r • g) z = b * proj (dy R) R z + a * size (dy R) z ^ 2 := by
    rw [size_sq]
    unfold proj
    rw [← integral_const_mul,← integral_const_mul]
    erw [← integral_add
      ((hi.integrable_mul hj).const_mul b) (hj.integrable_sq.const_mul a)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
    rw [h.slope (s,z),h.coord (s,z)]
    unfold b a
    ring
  rw [he,proj_normal h.axis h.unit,mul_zero,zero_add,abs_mul,abs_of_nonneg (sq_nonneg (size (dy R) z))] at hh
  rcases (size_nonneg (dy R) z).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]; exact size_nonneg _ _
  rw [h.length]
  apply le_of_mul_le_mul_left _ hz
  exact le_trans (le_of_eq (show size (dy R) z * (|proj R g z| * size (dy R) z) =
    |a| * size (dy R) z ^ 2 by unfold a; ring)) hh

end Axis

end Tangential.AxisLimit

