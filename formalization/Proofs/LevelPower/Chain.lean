module
public import Proofs.LevelPower.Scale

/-! Finite chains in the two form spaces, with uniform mass and shifted energy bounds. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

variable {b : Setup g h R}

structure Chain (b : Setup g h R) (S : Wall.System g h u) (k a d : ℝ)
    (N : ℕ) (X Y : ℕ → graph g.Ω) : Prop where
  start : Y 0 = X 0
  unit : ‖J g.Ω (X 0)‖ = 1
  smooth : ∀ j, Smooth (X j)
  lift : ∀ j, ∃ q, TubeMoment.Scalar g.ell q ∧ Rep (Y (j+1)) (jet (LevelPure.lift g h R q))
  full : ∀ j z, shifted S k (X j) z = (k+a)*⟪J g.Ω (X (j+1)),J g.Ω z⟫
  pure : ∀ j, Stationary b S k d (Y (j+1)) (Y j)
  forward : ∀ j, ‖J g.Ω (X j)‖ ≤ 1 ∧ shifted S k (X j) (X j) ≤ k+a
  backward : ∀ j ≤ N, ‖J g.Ω (Y (j+1))‖ ≤ 1 ∧ shifted S k (Y (j+1)) (Y (j+1)) ≤ d

lemma energy_le (r : S.Resolution) (hd : 0 < k+a) (hl : ∀ i : Fin m, r.l i.val ≤ a)
    {z : Coeff m} (hz : ‖J g.Ω (span r z)‖ ≤ 1) :
    shifted S k (span r z) (span r z) ≤ k+a := by
  rw [energy]
  refine le_trans (b:=(k+a)*‖J g.Ω (span r z)‖^2) ?_
    (mul_le_of_le_one_right hd.le (pow_le_one₀ (norm_nonneg _) hz))
  rw [mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (by linarith only [hl i]) (sq_nonneg _)

lemma chain (r : S.Resolution) (b : Setup g h R)
    (hb : Floor g h u k) (hk : 0 < k) (hd : 0 < d) (ha : 0 < k+a)
    (hl : ∀ i : Fin m, r.l i.val ≤ a) (ht : ¬ Trials g h u R (d-k) m) (N : ℕ) :
    ∃ X Y, Chain b S k a d N X Y := by
  obtain ⟨l⟩ := inverse b S hb hk hd
  obtain ⟨z,hz,he⟩ := unit r l ht N
  let p : ℕ → Coeff m := fun j => (next r k a)^[j] z
  let X := fun j => span r (p j)
  let Y := fun j => l.iter j (span r z)
  have hp (j : ℕ) : p (j+1) = next r k a (p j) := Function.iterate_succ_apply' ..
  have hx (j : ℕ) : ‖J g.Ω (X j)‖ ≤ 1 := by
    induction j with
    | zero => exact hz.le
    | succ j ih =>
      change ‖J g.Ω (span r (p (j+1)))‖ ≤ 1
      rw [hp]
      exact (contract r hb ha hl _).trans ih
  obtain ⟨f,hf,hs⟩ := smooth r z
  refine ⟨X,Y,rfl,hz,fun j => smooth r (p j),l.smooth_iter hf (hs.mono subset_closure),
    fun j w => ?_,fun j => l.solves _,fun j => ⟨hx j,energy_le r ha hl (z:=p j) (hx j)⟩,
    fun j hj => ⟨he _ (Nat.succ_le_succ hj),l.bound_energy he hj⟩⟩
  change shifted S k (span r (p j)) w = (k+a)*⟪J g.Ω (span r (p (j+1))),J g.Ω w⟫
  rw [hp,step r ha]

end Tangential.LevelPower
