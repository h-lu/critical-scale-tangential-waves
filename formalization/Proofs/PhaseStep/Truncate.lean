module
public import Proofs.PhaseStep.Step

/-! Finite truncations of coherent coefficient sequences and the first approximation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseStep
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw PhasePoly
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {p : Point}
  {A D W V R E : ℝ → Data} {K J : ℝ → Point → ℝ} {n : ℕ}
  {a B u v w z e r : Data} {k l m j : Point → ℝ} {t s : ℝ}

variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def trunc {X : Type} [AddCommGroup X] [Module ℝ X] (f : ℕ → X) (n : ℕ) :=
  fun t : ℝ => ∑ i ∈ Finset.range (n+1), t^i • f i

lemma trunc_zero {X : Type} [AddCommGroup X] [Module ℝ X] (f : ℕ → X) :
    trunc f 0 = fun _ => f 0 := by funext; simp [trunc]

lemma trunc_next {X : Type} [AddCommGroup X] [Module ℝ X] (f : ℕ → X) (n : ℕ) :
    trunc f (n+1) = append (n+1) (trunc f n) (f (n+1)) := by
  funext t
  rw [trunc,Finset.sum_range_succ]
  rfl

structure Inputs (g : Geometry) (c : Cells) (A : ℝ → Data) (B : ℕ → Data) : Prop where
  metric : Multipliers g c A
  start : A 0 = 1
  fixed : ∀ t, Same g c (A t) (A 0)
  upper : ∀ i, Coeff g c (B i)
  base : B 0 = PhaseScale.upper g c
  zero : ∀ i, Same g c (B (i+1)) 0

structure Expansion (g : Geometry) (A : ℝ → Data) (B : ℕ → Data)
    (k : ℕ → Point → ℝ) (u v : ℕ → Data) : Prop where
  speed : k 0 = PhaseScale.rate g c
  profile : u 0 = initial b g
  momentum : v 0 = first b g
  higher : ∀ n, Coefficient g c (k (n+1)) (u (n+1)) (v (n+1))
  good : ∀ n, Good b g A (trunc B (n+1)) (trunc k n) (trunc u n) (trunc v n) (n+1)

variable {B : ℕ → Data} (ha : Inputs g c A B)
include h hg ha

lemma begin_order :
    Good b g A (trunc B 1) (fun _ => PhaseScale.rate g c) (fun _ => initial b g)
      (fun _ => first b g) 1 := by
  have ht : Trial g c A (trunc B 1) (fun _ => PhaseScale.rate g c)
      (fun _ => initial b g) (fun _ => first b g) :=
    ⟨ha.metric,by
      rw [trunc_next,trunc_zero]
      exact (Inc.higher (PhasePoly.Poly.const (ha.upper 0)) (ha.upper 1) 0).hi,PhasePoly.Poly.const (rate_freq h hg),
      PhasePoly.Poly.const (initial_regular b h hg),PhasePoly.Poly.const (first_reg b h hg)⟩
  have hs : Start b g A (trunc B 1) (fun _ => PhaseScale.rate g c)
      (fun _ => initial b g) (fun _ => first b g) :=
    ⟨ha.start,by rw [trunc_next,trunc_zero,append_zero (Nat.succ_pos 0)]; exact ha.base,rfl,rfl,rfl⟩
  have hd : ∀ t, Same g c (trunc B 1 t) (trunc B 1 0) := by
    rw [trunc_next,trunc_zero]
    exact append_constant (f:=fun _ => B 0) (fun _ _ _ _ => rfl) (ha.zero 0) one_pos
  exact ⟨ht,hs,⟨ha.fixed,hd,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩,initial_order b h hg ht hs⟩

end Tangential.PhaseStep
