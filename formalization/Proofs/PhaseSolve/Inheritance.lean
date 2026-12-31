module
public import Proofs.PhaseSolve.Coupled

/-! Uniqueness on matching parameter slices, including at zero action. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSolve
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

variable {V : Set Point} {Y' W' : Point → H c.LStar} {n' m' : Point → ℝ}
  {z z' : Pt}

lemma trivial_solution (V : Set Point) : Coupled b V 0 0 0 0 := by
  refine ⟨⟨fun _ _ => contDiffAt_const,fun _ _ _ => (map_zero _).symm⟩,
    constant _ _,fun p _ => ?_,fun p _ => ?_,fun p _ => ?_,fun p _ => ?_,fun p _ => ?_⟩
  all_goals simp [numerator,solution_zero,Q]

lemma along {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {u : Point → A}
    (hu : ContDiffAt ℝ ∞ u (place z Z)) :
    ContinuousAt (fun p : Point => u (place z p.2.2)) (place z Z) :=
  hu.continuousAt.comp (f:=fun p : Point => place z p.2.2)
    (by unfold place; fun_prop)

variable {b}
lemma Coupled.agree (a : Coupled b U Y m W n) (a' : Coupled b V Y' m' W' n')
    (ho : IsOpen U) (ho' : IsOpen V)
    (hp : place z Z ∈ U) (hp' : place z' Z ∈ V)
    (he : ∀ X, place z X ∈ U → place z' X ∈ V →
      Y (place z X) = Y' (place z' X) ∧ m (place z X) = m' (place z' X)) :
    n (place z Z) = n' (place z' Z) ∧ W (place z Z) = W' (place z' Z) := by
  have heq : n (place z Z) = n' (place z' Z) := by
    have h₁ : ContinuousAt (fun p : Point => place z p.2.2) (place z Z) := by
      unfold place; fun_prop
    have h₂ : ContinuousAt (fun p : Point => place z' p.2.2) (place z Z) := by
      unfold place; fun_prop
    have hv : {p : Point | place z p.2.2 ∈ U ∧ place z' p.2.2 ∈ V} ∈ 𝓝 (place z Z) :=
      inter_mem (h₁.preimage_mem_nhds (ho.mem_nhds hp))
        (h₂.preimage_mem_nhds (ho'.mem_nhds hp'))
    refine through hv (along (a.basic.smooth _ hp))
      ((a'.basic.smooth _ hp').continuousAt.comp (f:=fun p : Point => place z' p.2.2) h₂) ?_
    intro p hq hz
    apply mul_left_cancel₀ (mul_pos two_pos hz).ne'
    have ht := a.rate _ hq.1
    rw [(he _ hq.1 hq.2).1,(he _ hq.1 hq.2).2] at ht
    exact ht.trans (a'.rate _ hq.2).symm
  refine ⟨heq,?_⟩
  rw [a.formula _ hp,a'.formula _ hp',heq,(he _ hp hp').1]
  rfl

lemma Coupled.vanish (a : Coupled b U Y m W n) (ho : IsOpen U)
    (hp : place z Z ∈ U) (he : ∀ X, place z X ∈ U →
      Y (place z X) = 0 ∧ m (place z X) = 0) :
    n (place z Z) = 0 ∧ W (place z Z) = 0 :=
  a.agree (trivial_solution b U) ho ho hp hp (fun X hX _ => he X hX)

end Tangential.PhaseSolve
