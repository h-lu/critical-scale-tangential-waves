module
public import Proofs.PhaseSeries.Atom

/-! Choice of small radii for a finite collection of derivative and jet requirements. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSeries
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → ℝ} {x : E} {ζ : Line}
  {i j k m n : ℕ} {δ a C r R : ℝ}

lemma scale_drop (hδ : 0 < δ) (hd : δ ≤ 1) (hk : k < j) :
    δ^j * (δ⁻¹)^k ≤ δ := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hk
  rw [hn,pow_add,pow_succ,inv_pow]
  calc
    _ = δ * δ^n := by field_simp
    _ ≤ _ := mul_le_of_le_one_right hδ.le (pow_le_one₀ hδ.le hd)

lemma atom_small (h : Cutoff ζ r R) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hk : k < j) (ha : 0 < a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, ‖iteratedFDeriv ℝ k (atom ζ δ f j) z‖ ≤ a := by
  obtain ⟨C,hC,hb⟩ := supported_bound (model_smooth h hf j) (model_support h hc j) k
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos ha hC))] with δ hδ hd ht z
  refine (scaled h hf hδ hd j k z).trans ?_
  rw [← mul_assoc,mul_right_comm]
  refine (mul_le_mul (scale_drop hδ hd hk) (hb _) (norm_nonneg _) (le_of_lt hδ)).trans ?_
  exact (le_div_iff₀ hC).mp ht

def budget (i : ℕ) := (1/2:ℝ)^i

lemma budget_pos (i : ℕ) : 0 < budget i := by unfold budget; positivity
lemma budget_sum : Summable budget :=
  summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

def demand (ζ : Line) (f : ℕ → E → ℝ) (i : ℕ) (δ : ℝ) : Prop :=
  ∀ m ≤ i, ∀ k < i-m, ∀ z, ‖iteratedFDeriv ℝ k (atom ζ δ (f i) (i-m)) z‖ ≤ budget i

lemma possible {f : ℕ → E → ℝ} (h : Cutoff ζ r R) (i : ℕ)
    (hf : ContDiff ℝ ∞ (f i)) (hc : HasCompactSupport (f i)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), demand ζ f i δ := by
  refine (eventually_all_finite (finite_Iic i)).mpr fun m _ => ?_
  exact (eventually_all_finite (finite_Iio (i-m))).mpr fun k hk =>
    atom_small h hf hc hk (budget_pos i)

end Tangential.PhaseSeries
