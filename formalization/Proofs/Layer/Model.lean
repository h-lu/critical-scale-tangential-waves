module
public import Proofs.Layer.Gain

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- In the enlarged coordinates z=x/h the reaction is quadratic.
Only the differential equation and a uniform value estimate are needed
on the open set O. All fields may be cut off away from O. -/
structure Model (ι : Type*) where
  O : Set Pt
  opened : IsOpen O
  h : ι → ℝ
  pos : ∀ i, 0 < h i
  one : ∀ i, h i ≤ 1
  q : Field
  qs : ContDiff ℝ ∞ q
  qc : HasCompactSupport q
  P : Field
  ps : ContDiff ℝ ∞ P
  U : ι → Field
  us : ∀ i, ContDiff ℝ ∞ (U i)
  C : ℝ
  cp : 0 < C
  approx : ∀ i x, h i • x ∈ O → |U i x - (|q (h i • x)/h i|)| ≤ C
  pde : ∀ i x, h i • x ∈ O →
    lap (U i) x = U i x ^ 2 - (q (h i • x)/h i)^2 - h i * P (h i • x)

namespace Model
variable {ι : Type*} (b : Model ι)

def Q (i : ι) : Field := (b.h i)⁻¹ • dilate b.q (b.h i)
def W (i : ι) : Field := fun x => 1 + |b.Q i x|
def V := b.U + b.U
def source (i : ι) : Field := b.h i • dilate b.P (b.h i)

lemma q_eq (i : ι) (x : Pt) : b.Q i x = b.q (b.h i • x)/b.h i := by
  rw [div_eq_inv_mul]
  rfl

lemma q_smooth (i : ι) : ContDiff ℝ ∞ (b.Q i) :=
  (smooth_dilate b.qs _).const_smul (b.h i)⁻¹

lemma one_le (i : ι) (x : Pt) : 1 ≤ b.W i x := le_add_of_nonneg_right (abs_nonneg _)
lemma wpos (i : ι) (x : Pt) : 0 < b.W i x := one_pos.trans_le (b.one_le i x)

lemma size (i : ι) (x : Pt) (hx : b.h i • x ∈ b.O) :
    |b.U i x - (|b.Q i x|)| ≤ b.C := by rw [b.q_eq];exact b.approx _ _ hx

lemma v_lower (i : ι) (x : Pt) (hx : b.h i • x ∈ b.O) :
    2*b.W i x - (2+2*b.C) ≤ b.V i x := by
  simp only [W,V,Pi.add_apply]
  linarith only [(abs_le.mp (b.size _ _ hx)).1]

lemma dist_square {x y : Pt} (h : y ∈ square x 1) : dist y x ≤ 1 := by
  rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le h.1 h.2

lemma weight_control :
    ∃ L : ℝ, 0 < L ∧ ∀ i x, ∀ y ∈ square x 1,
      b.W i x - L ≤ b.W i y ∧ b.W i y ≤ L * b.W i x := by
  obtain ⟨L,hL⟩ := b.qs.lipschitzWith_of_hasCompactSupport b.qc (by simp)
  have hl : 0 ≤ (L:ℝ) := L.coe_nonneg
  refine ⟨L+1,by positivity,fun i x y hy => ?_⟩
  have h := hL.dist_le_mul (b.h i • y) (b.h i • x)
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (b.pos i),Real.dist_eq] at h
  have he : |b.Q i y - b.Q i x| ≤ L := by
    rw [b.q_eq,b.q_eq,← sub_div,abs_div,abs_of_pos (b.pos i),div_le_iff₀ (b.pos i)]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (b.pos i).le (dist_square hy)) hl)
  have hv := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (b.Q i y) (b.Q i x)).trans he)
  unfold W
  constructor <;> linarith only [hl,hv.1,hv.2,mul_nonneg hl (abs_nonneg (b.Q i x))]

end Model

end Tangential.Wall.Layer
