module
public import Proofs.PowerSpace.Diagonal

/-! A spectral cut on a finite subspace as an ambient subspace with two orthogonality relations. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

structure Split (m A : Form M) (a : ℝ) (E L : Submodule ℝ M) : Prop where
  sub : L ≤ E
  low : ∀ x ∈ L, A x x ≤ a * m x x
  high : ∀ x ∈ E, Perp m L x → a * m x x ≤ A x x
  cross : ∀ x ∈ E, Perp m L x → ∀ y ∈ L, A x y = 0

lemma cut (hm : Metric m) (hA : Metric A) (E : Submodule ℝ M) [FiniteDimensional ℝ E]
    (a : ℝ) : ∃ L, Split m A a E L := by
  obtain ⟨v,q,h⟩ := basis hm hA E
  let L : Submodule ℝ M :=
    { carrier := {x | x ∈ E ∧ ∀ i, a ≤ q i → m x (v i) = 0}
      zero_mem' := ⟨E.zero_mem,fun i _ => by simp⟩
      add_mem' := fun {x y} hx hy =>
        ⟨E.add_mem hx.1 hy.1,fun i hi => by simp [hx.2 i hi,hy.2 i hi]⟩
      smul_mem' := fun s x hx => ⟨E.smul_mem s hx.1,fun i hi => by simp [hx.2 i hi]⟩ }
  have hs : L ≤ E := fun _ hx => hx.1
  have hv (i) (hi : q i < a) : v i ∈ L :=
    ⟨h.mem _,fun j hj => h.orth _ _ fun e => hi.not_ge (e.symm ▸ hj)⟩
  refine ⟨L,hs,?_,?_,?_⟩
  · intro x hx
    rw [h.form _ (hs hx) _ (hs hx),h.mass _ (hs hx) _ (hs hx),Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge (q i) a with hi|hi
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hi.le (mul_self_nonneg _)
    simp only [hx.2 i hi,mul_zero]
    exact le_rfl
  · intro x hx hp
    rw [h.form _ hx _ hx,h.mass _ hx _ hx,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge (q i) a with hi|hi
    · simp [hp _ (hv _ hi)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (mul_self_nonneg _)
  intro x hx hp y hy
  rw [h.form _ hx _ (hs hy)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge (q i) a with hi|hi
  · rw [hp _ (hv _ hi),mul_zero,zero_mul]
  rw [hy.2 i hi,mul_zero]

namespace Split
variable (e : Split m A a E L)
include e

lemma finite [FiniteDimensional ℝ E] : FiniteDimensional ℝ L :=
  Submodule.finiteDimensional_of_le e.sub

variable [FiniteDimensional ℝ L]

lemma energy (hm : Metric m) (hA : Metric A) (hx : x ∈ E) :
    A x x = A (hm.project L x) (hm.project L x) + A (hm.rest L x) (hm.rest L x) := by
  have hp := e.cross _ (hm.rest_mem L e.sub hx) (hm.perpendicular L x) _ (hm.project L x).property
  have he : A (hm.project L x) (hm.rest L x) = 0 := (hA.symm _ _).trans hp
  calc
    _ = A ((hm.project L x : M) + hm.rest L x) ((hm.project L x : M) + hm.rest L x) := by
      rw [hm.split]
    _ = _ := by simp only [map_add,LinearMap.add_apply,hp,he,add_zero,zero_add]

lemma rest_energy (hm : Metric m) (hA : Metric A) (hx : x ∈ E) :
    A x (hm.rest L x) = A (hm.rest L x) (hm.rest L x) := by
  have hp := e.cross _ (hm.rest_mem L e.sub hx) (hm.perpendicular L x) _ (hm.project L x).property
  rw [hA.symm]
  exact (congrArg (A (hm.rest L x)) (hm.split L x)).symm.trans
    (by rw [map_add,hp,zero_add])

lemma low_energy (hm : Metric m) (hx : x ∈ E) (hy : y ∈ L) :
    A x y = A (hm.project L x) y := by
  have hp := e.cross _ (hm.rest_mem L e.sub hx) (hm.perpendicular L x) y hy
  rw [Metric.rest,map_sub,LinearMap.sub_apply] at hp
  exact sub_eq_zero.mp hp

end Split

end Tangential.PowerSpace
