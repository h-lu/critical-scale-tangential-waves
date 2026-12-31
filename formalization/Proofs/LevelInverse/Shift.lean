module
public import Proofs.LevelPure.Smooth

/-! A uniformly chosen mass shift gives a coercive bilinear form on the Neumann graph. -/
@[expose] public noncomputable section
namespace Tangential.LevelInverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d t : ℝ} {R u f : Field} {v : Jet} {x y : graph g.Ω}
  {n N : ℕ}

def Floor (g : Geometry) (h : ℝ) (u : Field) (k : ℝ) :=
  ∀ v, HOne g.Ω v → (1-k)*g.mass v ≤ g.Q h u v

variable (S : Wall.System g h u)

def shifted (S : Wall.System g h u) (k : ℝ) : graph g.Ω →L[ℝ] graph g.Ω →L[ℝ] ℝ :=
  let j := J g.Ω
  let m : graph g.Ω →L[ℝ] graph g.Ω →L[ℝ] ℝ := (((innerSL ℝ (E:=H g.Ω)).comp j).flip.comp j).flip
  S.B - (-k+S.offset) • m

lemma apply (k : ℝ) (x y : graph g.Ω) :
    shifted S k x y = S.B x y - (-k+S.offset)*⟪J g.Ω x,J g.Ω y⟫ := rfl

lemma symmetric (k : ℝ) (x y : graph g.Ω) :
    shifted S k x y = shifted S k y x := by
  rw [apply,apply,S.symm x y,real_inner_comm (J g.Ω x)]

lemma diagonal (k : ℝ) (hx : Rep x v) :
    shifted S k x x = g.Q h u v + k * g.mass v := by
  rw [apply,S.diagonal hx,real_inner_self_eq_norm_sq,hx.mass]
  unfold Geometry.mass
  ring

lemma controls (hb : Floor g h u k) (x : graph g.Ω) : ‖J g.Ω x‖^2 ≤ shifted S k x x := by
  have hx := represents x
  rw [diagonal S k hx,hx.mass]
  have h := hb _ hx.form
  unfold Geometry.mass at h ⊢
  linarith only [h]

lemma coercive (hb : Floor g h u k) (hk : 0 < k) : IsCoercive (shifted S k) := by
  obtain ⟨A,hA,ht⟩ := S.coercive
  have hh : 0 ≤ S.offset := add_nonneg (sq_nonneg _) (norm_nonneg _)
  have hc : 0 < 1+S.offset := by positivity
  refine ⟨A/(1+S.offset),div_pos hA hc,fun x => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc]
  refine (ht x).trans ?_
  have hm := mul_le_mul_of_nonneg_right (controls S hb x) hh
  rw [add_comm 1, mul_add,mul_one]
  conv_lhs => rw [show S.B x x = shifted S k x x + (-k+S.offset)*‖J g.Ω x‖^2 by
    rw [apply,real_inner_self_eq_norm_sq,sub_add_cancel]]
  linarith only [hm,mul_nonneg hk.le (sq_nonneg (‖J g.Ω x‖))]

end Tangential.LevelInverse
