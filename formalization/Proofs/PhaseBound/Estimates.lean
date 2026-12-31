module
public import Proofs.PhaseBound.Norm

/-! The signed rates yield rapid, moderate and uniformly bounded families at any prescribed order. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

abbrev Rapid (D : Domain E) (n : ℕ) := Jets D (Decay D n)
abbrev Moderate (D : Domain E) (n : ℕ) := Jets D (Growth D n)
abbrev Bounded (D : Domain E) (n : ℕ) := Jets D (Rate D n 0)

lemma Moderate.lower (h : Moderate D n f) (hm : m ≤ n) : Moderate D m f := by
  apply h.map
  rintro f ⟨a,ha,hf⟩
  exact ⟨a,ha,hf.mono hm le_rfl⟩

lemma Rapid.lower (h : Rapid D n f) (hm : m ≤ n) : Rapid D m f :=
  h.map fun {_} hf a => (hf a).mono hm le_rfl

lemma Rapid.moderate (h : Rapid D n f) : Moderate D n f := h.map Decay.grow
lemma Rapid.rate (h : Rapid D n f) (a : ℝ) : Jets D (Rate D n a) f :=
  h.map fun {_} hf => hf a
lemma Rapid.bounded (h : Rapid D n f) : Bounded D n f := h.rate 0
lemma Bounded.moderate (h : Bounded D n f) : Moderate D n f :=
  h.map fun {_} hf => ⟨0,le_rfl,hf⟩

lemma Moderate.mul (h : Moderate D n f) (l : Moderate D m g) :
    Moderate D (n+m) (f*g) := h.product l Growth.mul
lemma Moderate.times (h : Moderate D n f) (l : Rapid D m g) :
    Rapid D (n+m) (f*g) := h.product l Growth.times
lemma Rapid.times (h : Rapid D n f) (l : Moderate D m g) :
    Rapid D (n+m) (f*g) := by rw [mul_comm,add_comm]; exact l.times h
lemma Rapid.mul (h : Rapid D n f) (l : Rapid D m g) : Rapid D (n+m) (f*g) :=
  h.times l.moderate
lemma Bounded.mul (h : Bounded D n f) (l : Bounded D m g) :
    Bounded D (n+m) (f*g) := by
  apply h.product l
  intro _ _ hh hk
  simpa only [add_zero] using hh.mul hk

lemma bounded_of (hf : smooth D f) (hb : ∀ m, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C*t^n) :
    Bounded D n f := by
  apply of_norm hf
  simpa [NormRate,weight] using hb

lemma rapid_of (hf : smooth D f) (hb : ∀ m, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t,
      exp (a*|D.normal x|) * ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C*t^n) :
    Rapid D n f := by
  intro m
  apply tier_decay
  intro a
  let b := |a|+1
  have ht : Jets D (Rate D n (-b)) f := by
    apply of_norm hf
    intro i
    obtain ⟨C,hC,h⟩ := hb i b (by unfold b; positivity)
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with t ht x hx
    rw [weight,neg_mul,exp_neg,← mul_assoc,mul_right_comm,← div_eq_mul_inv,
      le_div_iff₀ (exp_pos _),mul_comm]
    exact ht x hx
  exact (ht m).map fun {_} h => h.mono le_rfl (by unfold b; linarith [neg_le_abs a])

lemma Rapid.estimate [FiniteDimensional ℝ E] (h : Rapid D n f) (m : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.set t,
      exp (a*|D.normal x|) * ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C*t^n := by
  obtain ⟨C,hC,hb⟩ := (h.rate (-a)).norm m
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with t ht x hx
  have hh := ht x hx
  rwa [weight,neg_mul,exp_neg,← mul_assoc,mul_right_comm,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),mul_comm] at hh

end Tangential.PhaseBound
