module
public import Proofs.LevelInverse.Iterate

/-! Strict growth in every direction would provide the required symmetric trial space with the original index. -/
@[expose] public noncomputable section
namespace Tangential.LevelInverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d t : ℝ} {R u f : Field} {v : Jet} {x y : graph g.Ω}
  {n N : ℕ}

variable {b : Setup g h R} {S : Wall.System g h u}
namespace Inverse
variable (r : Inverse b S k d)

lemma strict (hu : r.size x 0 < r.size x (n+1)) :
    shifted S k (r.iter (n+1) x) (r.iter (n+1) x) < d * r.size x (n+1)^2 := by
  have ht := r.rise hu
  have hp : 0 < r.size x (n+1) := (norm_nonneg _).trans_lt ht
  rw [pow_two]
  exact (r.energy (r.iter n x)).trans_lt
    (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ht hp) r.pos)

lemma below (hu : r.size x 0 < r.size x (n+1)) (hv : Rep (r.iter (n+1) x) v) :
    Pure g h R v ∧ g.BelowLevel h u (d-k) v := by
  have hp : 0 < r.size x (n+1)^2 := sq_pos_of_pos ((norm_nonneg _).trans_lt hu)
  have he := r.strict hu
  unfold size at hp he
  rw [diagonal S k hv,hv.mass] at he
  refine ⟨(iff_mem b hv).mp (r.domain x n),hv.form,hp.trans_eq hv.mass,?_⟩
  unfold Geometry.mass at *
  linarith only [he]

lemma obstruction {i : ℕ} (w : Fin i → graph g.Ω) (n : ℕ)
    (ht : ¬ Trials g h u R (d-k) i) :
    ∃ z : Fin i → ℝ, z ≠ 0 ∧ ∀ j ≤ n+1,
      r.size (∑ l, z l • w l) j ≤ ‖J g.Ω (∑ l, z l • w l)‖ := by
  by_cases hh : ∃ z : Fin i → ℝ, z ≠ 0 ∧ r.size (∑ l, z l • w l) (n+1) ≤
      r.size (∑ l, z l • w l) 0
  · obtain ⟨z,hz,he⟩ := hh
    exact ⟨z,hz,fun _ hj => r.bounded he hj⟩
  push Not at hh
  apply False.elim ∘ ht
  refine ⟨fun l => rep (r.iter (n+1) (w l)),fun z hz => r.below (hh z hz) ?_⟩
  rw [map_sum]
  simp only [map_smul]
  exact Rep.sum _ fun _ _ => (represents _).smul _

lemma scale (t : ℝ) (x : graph g.Ω) (n : ℕ) :
    r.size (t • x) n = |t| * r.size x n := by
  simp only [size,map_smul,norm_smul,Real.norm_eq_abs]

lemma bound_energy (hu : ∀ j ≤ n+1, r.size x j ≤ 1) (hi : N ≤ n) :
    shifted S k (r.iter (N+1) x) (r.iter (N+1) x) ≤ d := by
  have hp : 0 ≤ r.size x (N+1) := norm_nonneg _
  have hh := (mul_le_of_le_one_left hp (hu N (Nat.le.step hi))).trans (hu _ (Nat.succ_le_succ hi))
  rw [r.step]
  apply (r.energy (r.iter N x)).trans
  apply mul_le_of_le_one_right r.pos.le
  change r.size x N * r.size x (N+1) ≤ 1
  exact hh

end Inverse

end Tangential.LevelInverse
