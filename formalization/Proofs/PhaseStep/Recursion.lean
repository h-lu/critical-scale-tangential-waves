module
public import Proofs.PhaseStep.Truncate

/-! One coherent all-orders solution of the formal equations. -/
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

structure Partial (g : Geometry) (A : ℝ → Data) (B : ℕ → Data) (n : ℕ) where
  K : ℝ → Point → ℝ
  W : ℝ → Data
  V : ℝ → Data
  k : Point → ℝ
  u : Data
  v : Data
  good : Good b g A (trunc B (n+1)) K W V (n+1)

variable {B : ℕ → Data} (ha : Inputs g c A B)

def Extends (a : Partial b g A B n) (d : Partial b g A B (n+1)) :=
  Coefficient g c d.k d.u d.v ∧ d.K = append (n+1) a.K d.k ∧
    d.W = append (n+1) a.W d.u ∧ d.V = append (n+1) a.V d.v

include h hg ha

lemma extend (n : ℕ) (a : Partial b g A B n) : ∃ d, Extends b a d := by
  obtain ⟨l,w,z,hc,hs⟩ := step b h hg a.good (Nat.succ_pos n) (ha.upper (n+1+1)) (ha.zero (n+1))
  rw [← trunc_next] at hs
  exact ⟨⟨_,_,_,l,w,z,hs⟩,hc,rfl,rfl,rfl⟩

theorem expansion : ∃ k u v, Expansion b g A B k u v := by
  let start : Partial b g A B 0 :=
    ⟨_,_,_,PhaseScale.rate g c,initial b g,first b g,begin_order b h hg ha⟩
  let path : ∀ n, Partial b g A B n :=
    Nat.rec (motive:=fun i => Partial b g A B i) start
      (fun i x => (extend b h hg ha i x).choose)
  have ht (i) : Extends b (path i) (path (i+1)) :=
    (extend b h hg ha i (path i)).choose_spec
  let k := fun i => (path i).k
  let u := fun i => (path i).u
  let v := fun i => (path i).v
  have he (i : ℕ) :
      (path i).K = trunc k i ∧ (path i).W = trunc u i ∧ (path i).V = trunc v i := by
    induction i with
    | zero => rw [trunc_zero,trunc_zero,trunc_zero]; exact ⟨rfl,rfl,rfl⟩
    | succ i ih =>
      obtain ⟨_,hk,hu,hv⟩ := ht i
      rw [hk,hu,hv,ih.1,ih.2.1,ih.2.2,trunc_next,trunc_next,trunc_next]
      exact ⟨rfl,rfl,rfl⟩
  refine ⟨k,u,v,rfl,rfl,rfl,fun i => (ht i).1,fun i => ?_⟩
  rw [← (he i).1,← (he i).2.1,← (he i).2.2]
  exact (path i).good

end Tangential.PhaseStep
