module
public import Proofs.PhaseBound.Support

/-! Conversion from all integral orders to the prescribed positive real exponents. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

lemma real_orders {S : ℝ → ℝ → Prop}
    (mono : ∀ {a b t}, a ≤ b → S a t → S b t)
    (h : ∀ n : ℕ, Estimate fun C t => S (C*t^n) t) : Flat S := by
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨C,hC,hb⟩ := h n
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,Wall.Jet.small_one] with t ht hp
  refine mono (mul_le_mul_of_nonneg_left ?_ hC.le) ht
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge hp.1 hp.2 hn.le

lemma flat [FiniteDimensional ℝ E] (h : ∀ n, Rapid D n f) (m : ℕ) (a : ℝ) :
    Flat fun e t => ∀ x ∈ D.set t,
      exp (a*|D.normal x|) * ‖iteratedFDeriv ℝ m (f t) x‖ ≤ e := by
  apply real_orders (fun {_ _ _} hab hh x hx => (hh x hx).trans hab)
  intro n
  obtain ⟨C,hC,hb⟩ := (h n).estimate m a
  exact ⟨C,hC,Wall.small_iff.mpr hb⟩

lemma Bounded.estimate [FiniteDimensional ℝ E] (h : Bounded D n f) (m : ℕ) :
    Estimate fun C t => ∀ x ∈ D.set t, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ C*t^n := by
  obtain ⟨C,hC,hb⟩ := h.norm m
  exact ⟨C,hC,Wall.small_iff.mpr (by simpa [weight] using hb)⟩

lemma flat_bounded [FiniteDimensional ℝ E] (h : ∀ n, Bounded D n f) (m : ℕ) :
    Flat fun e t => ∀ x ∈ D.set t, ‖iteratedFDeriv ℝ m (f t) x‖ ≤ e :=
  real_orders (fun {_ _ _} hab hh x hx => (hh x hx).trans hab)
    (fun n => (h n).estimate m)

end Tangential.PhaseBound
