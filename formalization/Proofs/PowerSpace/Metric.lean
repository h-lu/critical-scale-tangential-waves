module
public import Proofs.PowerSelect.Focus

/-! Algebraic mass and energy inner products on the space of frozen tests. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

abbrev Form (M : Type) [AddCommGroup M] [Module ℝ M] := LinearMap.BilinForm ℝ M

structure Metric {M : Type} [AddCommGroup M] [Module ℝ M] (m : Form M) : Prop where
  symm : ∀ x y, m x y = m y x
  nonneg : ∀ x, 0 ≤ m x x
  definite : ∀ x, m x x = 0 → x = 0

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

def length (m : Form M) (x : M) := √(m x x)

lemma length_nonneg (m : Form M) (x : M) : 0 ≤ length m x := sqrt_nonneg _

namespace Metric
variable (h : Metric m)

@[instance_reducible] def core (h : Metric m) : InnerProductSpace.Core ℝ M where
  inner := fun x y => m x y
  conj_inner_symm x y := by simpa using h.symm y x
  re_inner_nonneg x := h.nonneg x
  add_left x y z := by simp only [map_add,LinearMap.add_apply]
  smul_left x y r := by simp
  definite := h.definite

include h

lemma square (x : M) : length m x ^ 2 = m x x := sq_sqrt (h.nonneg _)

lemma positive (hx : x ≠ 0) : 0 < m x x :=
  (h.nonneg x).lt_of_ne (fun e => hx (h.definite x e.symm))

lemma cauchy (x y : M) : |m x y| ≤ length m x * length m y := by
  let := h.core
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := M)
  let := InnerProductSpace.ofCore h.core.toCore
  exact abs_real_inner_le_norm x y

lemma bound (x y : M) : m x y ≤ length m x * length m y :=
  (le_abs_self _).trans (h.cauchy x y)

lemma triangle (x y : M) : length m (x+y) ≤ length m x + length m y := by
  let := h.core
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := M)
  let := InnerProductSpace.ofCore h.core.toCore
  exact norm_add_le x y

lemma restrict (L : Submodule ℝ M) : Metric (m.restrict L) :=
  ⟨fun x y => h.symm x y,fun x => h.nonneg x,fun x hx => Subtype.ext (h.definite x hx)⟩

lemma regular : m.Nondegenerate := by
  constructor
  · exact fun x hx => h.definite x (hx x)
  exact fun x hx => h.definite x (hx x)

end Metric

lemma sqrt_scale (ha : 0 ≤ a) (he : a*m x x ≤ A y y) :
    √a * length m x ≤ length A y := by
  rw [length,length,← sqrt_mul ha]
  exact sqrt_le_sqrt he

lemma scale_sqrt (ha : 0 ≤ a) (he : A y y ≤ a*m x x) :
    length A y ≤ √a * length m x := by
  rw [length,length,← sqrt_mul ha]
  exact sqrt_le_sqrt he

end Tangential.PowerSpace
