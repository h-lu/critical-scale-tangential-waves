module
public import Proofs.Automatic.Energy

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {φ : Field} {r : ℝ}

def plant (z : Pt) (r : ℝ) (φ : Field) : Field := fun x => φ (r⁻¹ • (x-z))

lemma plant_lens (z : Pt) (r : ℝ) (φ : Field) :
    plant z r φ = Blowup.lens (-(r⁻¹ • z)) r⁻¹ φ := by
  funext x
  simp [plant,Blowup.lens,Blowup.move,sub_eq_add_neg,add_comm]

lemma plant_smooth (h : ContDiff ℝ ∞ φ) (z : Pt) (r : ℝ) :
    ContDiff ℝ ∞ (plant z r φ) := by rw [plant_lens]; exact Blowup.lens_smooth h _ _

lemma plant_compact (hc : HasCompactSupport φ) (z : Pt) (hr : 0 < r) :
    HasCompactSupport (plant z r φ) :=
  hc.comp_homeomorph ((Homeomorph.subRight z).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')))

lemma plant_integral (φ : Field) (z : Pt) (hr : 0 < r) :
    (∫ x, plant z r φ x) = r^2 * ∫ x, φ x := by
  unfold plant
  rw [integral_sub_right_eq_self (fun x => φ (r⁻¹ • x)),Measure.integral_comp_inv_smul_of_nonneg
    volume φ hr.le,smul_eq_mul]
  simp [Pt,Module.finrank_prod]

lemma plant_mass (φ : Field) (z : Pt) (hr : 0 < r) :
    (∫ x, (plant z r φ x)^2) = r^2 * ∫ x, φ x^2 :=
  plant_integral (fun x => φ x^2) z hr

lemma plant_energy (h : ContDiff ℝ ∞ φ) (z : Pt) (hr : 0 < r) :
    (∫ x, gradSq (plant z r φ) x) = ∫ x, gradSq φ x := by
  have he : gradSq (plant z r φ) = fun x => (r⁻¹)^2 * plant z r (gradSq φ) x := by
    funext x
    simp only [plant_lens,gradSq,Blowup.lens_x (h.differentiable (by simp)),
      Blowup.lens_y (h.differentiable (by simp)),Pi.smul_apply,smul_eq_mul,
      mul_pow]
    rw [← mul_add]
    rfl
  rw [he,integral_const_mul,plant_integral _ _ hr,inv_pow,inv_mul_cancel_left₀
    (sq_pos_of_pos hr).ne']

lemma grad_integrable (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (gradSq φ) := by
  have hh : ContDiff ℝ 1 φ := hs.of_le (by simp)
  apply (grad_cont hs).integrable_of_hasCompactSupport
  unfold gradSq
  simp only [sq]
  exact ((Trace.compact_x hh hc).mul_right (f':=dx φ)).add
    ((Trace.compact_y hh hc).mul_right (f':=dy φ))

end Tangential.Wall.Automatic
