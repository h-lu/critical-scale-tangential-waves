module
public import Proofs.PowerSpace.Split

/-! Uniform comparison of the low projections when the ambient rank is at most the scalar rank. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

def Angle (m : Form M) (L D : Submodule ℝ M) (r : ℝ) :=
  ∀ x ∈ L, ∃ y ∈ D, m x x = m x y ∧ length m y ≤ r * length m x

lemma inject {N : Type} [AddCommGroup N] [Module ℝ N]
    {p : M →ₗ[ℝ] N} (h : ∀ x, p x = 0 → x = 0) : Function.Injective p := by
  intro x y he
  exact sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))

lemma compare_rank (hm : Metric m) (e : Split m A a E L)
    (hs : D ≤ E) (h : ∀ y ∈ D, A y y ≤ b * m y y) (hb : b < a)
    [FiniteDimensional ℝ L] : Function.Injective ((hm.project L).comp D.subtype) := by
  refine inject fun y hy => ?_
  have h₁ := e.high _ (hs y.property) (hm.perp_of_zero L hy)
  have h₂ := h _ y.property
  by_contra hz
  have hp : 0 < m y y := hm.positive (by intro h; exact hz (Subtype.ext h))
  exact (mul_lt_mul_of_pos_right hb hp).not_ge (h₁.trans h₂)

lemma comparison (hm : Metric m) (hA : Metric A) (e : Split m A a E L)
    (hy : y ∈ E) (hl : A y y ≤ b * m y y) (ha : 0 < a) (hb : b < a)
    [FiniteDimensional ℝ L] :
    length m y ≤ √(a/(a-b)) * length m (hm.project L y) := by
  have h₁ := e.high _ (hm.rest_mem L e.sub hy) (hm.perpendicular L y)
  have h₂ := hA.nonneg (hm.project L y)
  have h₃ := e.energy hm hA hy
  have h₄ := congrArg (a * ·) (hm.square_sum L y)
  apply scale_sqrt (div_nonneg ha.le (sub_nonneg.mpr hb.le))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hb)]
  linarith only [h₁,h₂,h₃,h₄,hl]

theorem angle (hm : Metric m) (hA : Metric A) (e : Split m A a E L)
    (f : Split m A b S D) (hs : S ≤ E) (ha : 0 < a) (hb : b < a)
    [FiniteDimensional ℝ E] (hr : finrank ℝ L ≤ finrank ℝ D) :
    Angle m L D (√(a/(a-b))) := by
  let := e.finite
  let := Submodule.finiteDimensional_of_le hs
  let := f.finite
  have hi := compare_rank hm e (f.sub.trans hs) f.low hb
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  have hp := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hh hr)).mp hi
  intro x hx
  obtain ⟨y,hy⟩ := hp ⟨x,hx⟩
  have he : (hm.project L y : M) = x := congrArg Subtype.val hy
  have hv := comparison hm hA e (hs (f.sub y.property)) (f.low _ y.property) ha hb
  rw [he] at hv
  exact ⟨y,y.property,by rw [hm.symm x y,← hm.projected L y hx,he],hv⟩

theorem angle_bound (hm : Metric m) (hr : 0 ≤ r) (h : Angle m L D r)
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ D] (x : M) :
    length m x ≤ r * (length m (hm.project D x) + length m (hm.rest L x)) +
      length m (hm.rest L x) := by
  obtain ⟨y,hy,he,hb⟩ := h _ (hm.project L x).property
  have hk : m (hm.project L x) y = m (hm.project D x) y - m (hm.rest L x) y := by
    rw [hm.projected D x hy,Metric.rest,map_sub,LinearMap.sub_apply,sub_sub_cancel]
  have hl : length m (hm.project L x) ≤
      r * (length m (hm.project D x) + length m (hm.rest L x)) := by
    apply divide_length hm (mul_nonneg hr (add_nonneg (length_nonneg ..) (length_nonneg ..)))
    rw [he,hk]
    calc
      _ ≤ (length m (hm.project D x) + length m (hm.rest L x)) * length m y := by
        rw [add_mul,sub_eq_add_neg]
        exact add_le_add (hm.bound _ _) ((neg_le_abs _).trans (hm.cauchy _ _))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb
        (add_nonneg (length_nonneg ..) (length_nonneg ..))).trans_eq (by ring)
  exact (congrArg (length m) (hm.split L x)).symm.trans_le
    ((hm.triangle _ _).trans (add_le_add_left hl _))

end Tangential.PowerSpace
