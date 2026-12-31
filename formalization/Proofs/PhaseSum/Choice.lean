module
public import Proofs.PhaseSum.Pulse

/-! One diagonal choice for all exponential weights and spatial derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {F : ℕ → E → ℝ} {x : E}
  {ζ v : Line} {ε : ℕ → ℝ} {i j k m n : ℕ} {δ a C r t : ℝ}

structure Coefficients (U : Set E) (σ : E → ℝ) (F : ℕ → E → ℝ) : Prop where
  reg : ∀ i, ∀ x ∈ U, ContDiffAt ℝ ∞ (F i) x
  bound : ∀ i k, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U,
    exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C

def Limit (U : Set E) (σ : E → ℝ) (F : ℕ → E → ℝ) (i k : ℕ)
    (a : ℝ) (v : Line) (C : ℝ) :=
  ∀ t : ℝ, ∀ x ∈ U, |v t| * (exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (F i) x‖) ≤ C

def Requirement (U : Set E) (σ : E → ℝ) (F : ℕ → E → ℝ) (ζ : Line) (i : ℕ) (δ : ℝ) :=
  ∀ k ≤ i, ∀ j ≤ i,
    (0 < j → Limit U σ F i k (i+1) (monomial ζ δ j) (budget i)) ∧
    (1 < j → Limit U σ F i k (i+1) (deriv (monomial ζ δ j)) (budget i))

lemma possible (hz : Cutoff ζ (1/2) 1) (hf : Coefficients U σ F) (i : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Requirement U σ F ζ i δ := by
  refine (eventually_all_finite (finite_Iic i)).mpr fun k _ => ?_
  refine (eventually_all_finite (finite_Iic i)).mpr fun j _ => ?_
  obtain ⟨B,hB,hb⟩ := hf.bound i k (i+1) (by positivity)
  obtain ⟨D,hD,hh⟩ := scaled_bounds hz j
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos (budget_pos i) (mul_pos hD hB)))]
    with δ hd he hδ
  change 0 < δ at hd
  have key (v : Line) (hv : ∀ t, |v t| ≤ δ*D) : Limit U σ F i k (i+1) v (budget i) := by
    intro t x hx
    refine (mul_le_mul (hv t) (hb x hx) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hD hB)).mp hδ
  constructor
  · intro hj
    apply key
    intro t
    exact (hh δ hd t).1.trans (mul_le_mul_of_nonneg_right
      (by simpa only [pow_zero,mul_one] using scale_drop hd he hj) hD.le)
  intro hj
  apply key
  intro t
  exact (hh δ hd t).2.trans (mul_le_mul_of_nonneg_right
    (by simpa only [pow_one] using scale_drop hd he hj) hD.le)

structure Radii (ζ : Line) (ε : ℕ → ℝ) : Prop where
  cut : Cutoff ζ (1/2) 1
  pos : ∀ i, 0 < ε i
  small : ∀ i, ε i ≤ budget i

lemma radii (hz : Cutoff ζ (1/2) 1) {A : ℕ → ℝ → Prop}
    (ha : ∀ i, ∀ᶠ δ in 𝓝[>] (0:ℝ), A i δ) :
    ∃ ε, Radii ζ ε ∧ ∀ i, A i (ε i) := by
  have ex (i : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ budget i ∧ A i δ :=
    ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (budget_pos i))).and (ha i))).exists
  choose ε hp hb he using ex
  exact ⟨ε,⟨hz,hp,hb⟩,he⟩

structure Ready (U : Set E) (σ : E → ℝ) (F : ℕ → E → ℝ)
    (ζ : Line) (ε : ℕ → ℝ) : Prop extends Coefficients U σ F where
  radii : Radii ζ ε
  cost : ∀ i, Requirement U σ F ζ i (ε i)

end Tangential.PhaseSum
