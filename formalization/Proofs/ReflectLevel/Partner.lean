module
public import Proofs.ReflectLevel.Subspace

/-! Finite-dimensional control of the reflected component in the shifted energy. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall Deformation

variable {g : Geometry} {h η θ a c d K : ℝ} {u R : Field} {w : Double} {n : ℕ}

namespace Trial
variable {b : Family g h u R} (t : Trial b n)

def cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :=
  ‖B‖

lemma cap_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) : B x x ≤ cap B * ‖x‖^2 := by
  rw [cap,sq,← mul_assoc]
  exact ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans (B.le_opNorm₂ x x)

lemma cap_nn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    0 ≤ cap B := norm_nonneg B

def size := cap b.S.B * ∑ i, ‖t.back i‖^2

lemma size_nonneg : 0 ≤ t.size :=
  mul_nonneg (cap_nn _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma norm_back (z : Coeff n) :
    ‖∑ i, z i • t.back i‖^2 ≤ (∑ i, z i ^ 2) * ∑ i, ‖t.back i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |z i|) (fun i => ‖t.back i‖)

lemma partner (z : Coeff n) : b.energy (t.sum z).2 ≤ t.size * g.mass (t.sum z).1 := by
  let x := ∑ i, z i • t.back i
  have he : b.energy (t.sum z).2 = b.S.B x x := (b.S.diagonal (t.tail z)).symm
  rw [he,t.square,size]
  calc
    _ ≤ cap b.S.B * ‖x‖^2 := cap_bound b.S.B x
    _ ≤ cap b.S.B * ((∑ i, z i ^ 2) * ∑ i, ‖t.back i‖^2) :=
      mul_le_mul_of_nonneg_left (t.norm_back z) (cap_nn _)
    _ = _ := by ring

lemma combined (hη : η ∈ Icc (0:ℝ) 1) (z : Coeff n) :
    b.paired η (t.sum z) ≤ (b.r.l n + b.shift + (1-η)*t.size) *
      (left η * g.mass (t.sum z).1) := by
  have h₁ := mul_le_mul_of_nonneg_left (t.leading z) (weights hη).1.le
  have h₂ := mul_le_mul_of_nonneg_left (t.partner z) (weights hη).2
  have h₃ : right η ≤ left η * (1-η) := by
    unfold right left
    nlinarith only [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg t.size_nonneg
    (mass_sq_nonneg g.Ω (t.sum z).1.1))
  change right η * (t.size * g.mass (t.sum z).1) ≤
    left η * (1-η) * (t.size * g.mass (t.sum z).1) at h₄
  unfold Family.paired
  linarith only [h₁,h₂,h₄]

end Trial

end Tangential.ReflectLevel
