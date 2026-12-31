module
public import Proofs.Small.Nonlinear

/-! Existence of an exact correction by the metric fixed point
theorem. The third equation is the orthogonality condition. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
open scoped NNReal RealInnerProductSpace
variable {c : Cells} (b : Frame c tau) {t : ℝ}

def ball := (good b : Set Triple) ∩ {x | ‖x‖ ≤ rad}
lemma complete : CompleteSpace (ball b) :=
  ((closed_good b).inter (isClosed_le continuous_norm continuous_const)).completeSpace_coe
lemma inhabited_ball : Nonempty (ball b) :=
  ⟨⟨0,(good b).zero_mem,by rw [Set.mem_ofPred_eq,norm_zero]; exact rad_pos.le⟩⟩

lemma step (ht : t ∈ seg) (x : ball b) :
    ∃ y : ball b, linear b t y = rhs b t x := by
  obtain ⟨y,hy,he⟩ := solve b ht (rhs_mem b t x.property.1)
  have hh := inverse_bound ht hy (by rw [he,rhs_zero])
  rw [he] at hh
  exact ⟨⟨y,hy,hh.trans (rhs_bound b ht x.property.2)⟩,he⟩

lemma contraction (ht : t ∈ seg) {f : ball b → ball b}
    (hf : ∀ x, linear b t (f x) = rhs b t x) : ContractingWith (3/100:ℝ≥0) f := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hh := inverse_bound ht ((good b).sub_mem (f x).property.1 (f y).property.1)
    (by rw [linear_sub,hf,hf,Prod.snd_sub,Prod.snd_sub,rhs_zero,rhs_zero,sub_zero])
  rw [linear_sub,hf,hf] at hh
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
  push_cast
  have hl := rhs_lip b ht x.property.2 y.property.2
  unfold rad at hl
  linarith only [hh,hl,norm_nonneg ((x:Triple)-(y:Triple))]

structure Solved (t : ℝ) (x : Triple) : Prop where
  mem : x ∈ good b
  bound : ‖x‖ ≤ rad
  eqn : linear b t x = rhs b t x

theorem correction_exists (ht : t ∈ seg) : ∃ x, Solved b t x := by
  choose f hf using step b ht
  have : CompleteSpace (ball b) := complete b
  have : Nonempty (ball b) := inhabited_ball b
  have hc := contraction b ht hf
  let x := hc.fixedPoint f
  have he : f x = x := hc.fixedPoint_isFixedPt
  have hl := hf x
  rw [he] at hl
  exact ⟨x,x.property.1,x.property.2,hl⟩

open scoped Classical in
def sol (t : ℝ) : Triple :=
  if h : t ∈ seg then (correction_exists b h).choose else 0

lemma solution (ht : t ∈ seg) : Solved b t (sol b t) := by
  rw [sol,dite_eq_left ht]
  exact (correction_exists b ht).choose_spec

lemma ortho (ht : t ∈ seg) : ⟪b.R (sol b t).2.1,b.R (G b)⟫ = 0 := by
  change (linear b t (sol b t)).2.2 = 0
  rw [(solution b ht).eqn,rhs_zero]

end Tangential.Small
