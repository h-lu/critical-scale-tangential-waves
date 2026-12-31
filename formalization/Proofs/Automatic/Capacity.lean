module
public import Proofs.Automatic.Average

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {φ : Field} {ε r : ℝ}

lemma Plateau.halve (h : Plateau φ) :
    ∃ ψ, Plateau ψ ∧ (∫ x, gradSq ψ x) = (1/2:ℝ) * ∫ x, gradSq φ x := by
  obtain ⟨R,hr,hb⟩ := h.radius
  have hh := one_pos.trans_le hr
  have he (x : Pt) (hx : x ∈ tsupport φ) :=
    h.inside (z:=0) (x:=x) hh (by rw [dist_zero_right]; exact hb _ hx)
  refine ⟨_,h.avg (h.widen hr),(avg_energy h (h.widen hr) he).trans ?_⟩
  rw [plant_energy h.smooth _ hh]
  ring

/-- In dimension two, concentric cutoffs at disjoint gradient supports
have the same Dirichlet integral. Averaging halves it at every step. -/
lemma capacity (hε : 0 < ε) : ∃ φ, Plateau φ ∧ (∫ x, gradSq φ x) < ε := by
  obtain ⟨φ,hφ⟩ := initial
  have he (n : ℕ) : ∃ ψ, Plateau ψ ∧ (∫ x, gradSq ψ x) = (1/2:ℝ)^n * ∫ x, gradSq φ x := by
    induction n with
    | zero => exact ⟨φ,hφ,by simp⟩
    | succ n ih =>
      obtain ⟨ψ,hψ,hi⟩ := ih
      obtain ⟨χ,hχ,ht⟩ := hψ.halve
      exact ⟨χ,hχ,by rw [ht,hi,pow_succ',mul_assoc]⟩
  have hl : Tendsto (fun n : ℕ => (1/2:ℝ)^n * ∫ x, gradSq φ x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (∫ x, gradSq φ x)
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  obtain ⟨ψ,hψ,hi⟩ := he n
  exact ⟨ψ,hψ,hi.trans_lt hn⟩

structure TestAt (x : Pt) (r R D ε : ℝ) (φ : Field) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  inside : ∀ y, dist y x ≤ r → φ y = 1
  outside : ∀ y, R*r < dist y x → φ y = 0
  cost : (∫ y, gradSq φ y) < ε
  mass : (∫ y, φ y^2) ≤ D*r^2

theorem tests (hε : 0 < ε) :
    ∃ R D : ℝ, 1 ≤ R ∧ 0 < D ∧ ∀ x : Pt, ∀ r : ℝ, 0 < r → ∃ φ, TestAt x r R D ε φ := by
  obtain ⟨φ,hφ,ht⟩ := capacity hε
  obtain ⟨R,hR,hb⟩ := hφ.radius
  refine ⟨R,max 1 (∫ x, φ x^2),hR,one_pos.trans_le (le_max_left ..),fun x r hr =>
    ⟨plant x r φ,plant_smooth hφ.smooth _ _,plant_compact hφ.compact _ hr,
      fun _ h => (hφ.inside hr h).self_of_nhds,?_,(plant_energy hφ.smooth _ hr).trans_lt ht,?_⟩⟩
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport (f:=φ)
    intro hm
    have hi := hb _ hm
    rw [plant_norm hr,div_le_iff₀ hr] at hi
    exact hy.not_ge hi
  rw [plant_mass _ _ hr,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)

end Tangential.Wall.Automatic
