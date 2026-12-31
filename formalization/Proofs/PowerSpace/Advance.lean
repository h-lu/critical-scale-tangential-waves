module
public import Proofs.PowerSpace.Angle

/-! Contraction of the high part of the full forward powers and of the low part of the scalar inverse powers. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}


def Step (m A : Form M) (k : ℝ) (x y : M) (E : Submodule ℝ M) (t : ℝ) :=
  ∀ v ∈ E, |A x v - k * m y v| ≤ t * length A v

lemma scaled_bound (hm : Metric m) (ha : 0 < a)
    (hx : a*m x x ≤ A x x) (hy : a*m y y ≤ A y y) :
    m x y ≤ length A x * length A y / a := by
  have hh := mul_le_mul (sqrt_scale ha.le hx) (sqrt_scale ha.le hy)
    (mul_nonneg (sqrt_nonneg _) (length_nonneg ..)) (length_nonneg ..)
  rw [mul_mul_mul_comm,← sq,sq_sqrt ha.le] at hh
  exact (hm.bound _ _).trans ((le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le hh))

lemma high_step (hm : Metric m) (hA : Metric A) (e : Split m A a E L)
    [FiniteDimensional ℝ L] (hk : 0 ≤ k) (ha : 0 < a) (ht : 0 ≤ t)
    (hx : x ∈ E) (hy : y ∈ E) (hs : Step m A k x y E t) :
    length A (hm.rest L x) ≤ k/a * length A (hm.rest L y) + t := by
  have hp := hm.rest_mem L e.sub hx
  have hq := hm.rest_mem L e.sub hy
  have he := scaled_bound hm ha (e.high _ hq (hm.perpendicular _ _))
    (e.high _ hp (hm.perpendicular _ _))
  have hh := (le_of_abs_le (hs _ hp))
  rw [e.rest_energy hm hA hx] at hh
  have hr : m (hm.rest L y) (hm.rest L x) = m y (hm.rest L x) := by
    have h0 := (hm.symm _ _).trans (hm.perpendicular L x _ (hm.project L y).property)
    change m (y - (hm.project L y : M)) (hm.rest L x) = _
    rw [map_sub,LinearMap.sub_apply,h0,sub_zero]
  rw [← hr] at hh
  apply divide_length hA (add_nonneg (mul_nonneg (div_nonneg hk ha.le) (length_nonneg ..)) ht)
  exact (sub_le_iff_le_add'.mp hh).trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left he hk) _).trans_eq (by ring))

lemma low_step (hm : Metric m) (hA : Metric A) (f : Split m A b S D)
    [FiniteDimensional ℝ D] (hd : 0 < d) (hb : 0 < b) (ht : 0 ≤ t)
    (hy : y ∈ S) (hs : Step m A d y x S t) :
    length m (hm.project D x) ≤ b/d * length m (hm.project D y) + t*√b/d := by
  have hx := (hm.project D x).property
  have hi := (hm.project D y).property
  have h₁ := scale_sqrt hb.le (f.low _ hi)
  have h₂ := scale_sqrt hb.le (f.low _ hx)
  have h₃ := (hA.bound _ _).trans (mul_le_mul h₁ h₂ (length_nonneg ..)
    (mul_nonneg (sqrt_nonneg _) (length_nonneg ..)))
  rw [mul_mul_mul_comm,← sq,sq_sqrt hb.le] at h₃
  have hh := (neg_le_abs _).trans (hs _ (f.sub hx))
  rw [neg_sub,f.low_energy hm hy hx,← hm.projected D x hx] at hh
  apply divide_length hm (add_nonneg (mul_nonneg (div_nonneg hb.le hd.le) (length_nonneg ..))
    (by positivity))
  apply le_of_mul_le_mul_left _ hd
  exact (sub_le_iff_le_add'.mp hh).trans ((add_le_add h₃
    (mul_le_mul_of_nonneg_left h₂ ht)).trans_eq (by field_simp))

lemma mass_le (h : ∀ x, m x x ≤ A x x) (x) : length m x ≤ length A x :=
  sqrt_le_sqrt (h _)

end Tangential.PowerSpace
