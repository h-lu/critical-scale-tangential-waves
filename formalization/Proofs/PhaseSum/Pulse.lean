module
public import Proofs.PhaseSeries.Tail

/-! Uniform bounds for cutoff powers and their first derivatives in the small parameter. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {F : ℕ → E → ℝ} {x : E}
  {ζ v : Line} {ε : ℕ → ℝ} {i j k m n : ℕ} {δ a C r t : ℝ}

def monomial (ζ : Line) (δ : ℝ) (j : ℕ) : Line := fun t => ζ (t/δ)*t^j

lemma mono_smooth (hz : Cutoff ζ (1/2) 1) (δ : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (monomial ζ δ j) :=
  (hz.1.comp (contDiff_id.div_const _)).mul (contDiff_id.pow _)

lemma rescale (ζ : Line) (hd : 0 < δ) (j : ℕ) :
    monomial ζ δ j = fun t => δ^j * pulse ζ j (t/δ) := by
  funext t
  rw [monomial,pulse,div_pow]
  field_simp

lemma scaled_bounds (hz : Cutoff ζ (1/2) 1) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ t : ℝ,
      |monomial ζ δ j t| ≤ δ^j * C ∧
      |deriv (monomial ζ δ j) t| ≤ δ^j * δ⁻¹ * C := by
  obtain ⟨B,hB,hb⟩ := pulse_bound hz j 0
  obtain ⟨D,hD,hh⟩ := pulse_bound hz j 1
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
  simp only [norm_iteratedFDeriv_one,← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs] at hh
  refine ⟨B+D,by positivity,fun δ hd t => ?_⟩
  have hp := ((pulse_smooth hz j).differentiable (by simp) (t/δ)).hasDerivAt
  have he := (hp.comp t ((hasDerivAt_id' t).div_const δ)).const_mul (δ^j)
  rw [rescale ζ hd]
  constructor
  · rw [abs_mul,abs_of_pos (pow_pos hd _)]
    exact mul_le_mul_of_nonneg_left ((hb _).trans (by linarith)) (by positivity)
  change |deriv (fun x => δ^j * (pulse ζ j ∘ fun y => y/δ) x) t| ≤ _
  rw [he.deriv,one_div,abs_mul,abs_mul,abs_of_pos (pow_pos hd _),abs_of_pos (inv_pos.mpr hd),
    mul_comm _ δ⁻¹,← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hh _).trans (by linarith)) (by positivity)

def piece (ζ : Line) (ε : ℕ → ℝ) (m i : ℕ) : Line :=
  if m ≤ i then monomial ζ (ε i) (i-m) else 0

lemma piece_smooth (hz : Cutoff ζ (1/2) 1) (ε : ℕ → ℝ) (m i : ℕ) :
    ContDiff ℝ ∞ (piece ζ ε m i) := by
  rw [piece]
  split
  · exact mono_smooth hz _ _
  exact contDiff_const

lemma piece_zero (ζ : Line) (ε : ℕ → ℝ) (i : ℕ) :
    piece ζ ε 0 i = monomial ζ (ε i) i := by simp [piece]

end Tangential.PhaseSum
