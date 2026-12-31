module
public import Proofs.PowerSpace.Chain

/-! Only two contracting factors survive the projection comparison. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

variable {N : ℕ} {X Y : ℕ → M} {S₀ : Submodule ℝ M} {B : ℝ}

def estimate (k d a b r : ℝ) (N : ℕ) (t B : ℝ) :=
  let F := (k/a)^N * B + N*t
  let G := (b/d)^N * B + N*(t*√b/d)
  r * (G+F) + F

theorem estimate_length (e : Prepared m A k d a b r S₀)
    (h : Chain m A k d S₀ N X Y t B) (ht : 0 ≤ t) :
    length m (X 0) ≤ estimate k d a b r N t B := by
  let E₀ := Submodule.span ℝ (X '' Iic N)
  let D₀ := Submodule.span ℝ ((fun j => Y (j+1)) '' Iio N)
  have hE : FiniteDimensional ℝ E₀ :=
    FiniteDimensional.span_of_finite _ ((finite_Iic _).image X)
  have hD : FiniteDimensional ℝ D₀ :=
    FiniteDimensional.span_of_finite _ ((finite_Iio _).image _)
  have hs₀ : D₀ ≤ S₀ := Submodule.span_le.mpr (by
    rintro _ ⟨j,hj,rfl⟩
    exact h.scalar j hj)
  obtain ⟨E,S,L,D,h₁,h₂,h₃,h₄,h₅,p,q,he⟩ := e.spaces E₀ D₀ hE hD hs₀
  let := p.finite
  let := Submodule.finiteDimensional_of_le h₄
  let := q.finite
  have hF := forward e h p (fun j hj => h₂ (Submodule.subset_span (mem_image_of_mem X hj))) ht
  have hG := backward e h q
    (fun j hj => h₃ (Submodule.subset_span (mem_image_of_mem (fun i => Y (i+1)) hj))) h₅ ht
  exact (angle_bound e.mass e.size he (X 0)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hG hF) e.size) hF)

def budget (C : ℝ) (N l : ℕ) := C * (N+2) * 3^l

def loss (C : ℝ) (N l : ℕ) := budget C N l / 4^l

lemma budget_pos {C : ℝ} (hC : 0 < C) (N l : ℕ) : 0 < budget C N l := by
  unfold budget
  positivity

lemma loss_pos {C : ℝ} (hC : 0 < C) (N l : ℕ) : 0 < loss C N l :=
  div_pos (budget_pos hC _ _) (by positivity)

end Tangential.PowerSpace
