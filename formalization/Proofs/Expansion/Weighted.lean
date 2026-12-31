module
public import Proofs.Expansion.Coefficients

@[expose] public noncomputable section
namespace Tangential.Wall.Expansion
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Jet

variable {δ b h : ℝ} {F : Data} {f u : Field} {p : Pt}

lemma mixed_local (h : f =ᶠ[𝓝 p] u) (i j : ℕ) : mixed f i j p = mixed u i j p := by
  rw [mixed_eq,mixed_eq]
  have he {f u : Field} (h : f =ᶠ[𝓝 p] u) (D : Field → Field)
      (hd : ∀ {x : Pt} {v w : Field}, v =ᶠ[𝓝 x] w → D v x = D w x) (n : ℕ) :
      D^[n] f =ᶠ[𝓝 p] D^[n] u := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.eventuallyEq_nhds.mono fun _ ht => hd ht
  exact (he (he h dy local_dy _) dx local_dx _).eq_of_nhds

lemma mixed_mul (a : ℝ) (f : Field) (i j : ℕ) (p : Pt) :
    mixed (a • f) i j p = a * mixed f i j p := by
  rw [mixed_eq,mixed_eq]
  have he (D : Field → Field) (hd : ∀ u, D (a • u) = a • D u) (n : ℕ) (u : Field) :
      D^[n] (a • u) = a • D^[n] u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,hd,Function.iterate_succ_apply']
  rw [he dy (dy_smul a),he dx (dx_smul a)]
  rfl

lemma weight (hb : 0 < b) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, Real.exp (-b*|s|) * (1+|s|)^n ≤ D := by
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  refine ⟨Real.exp b * n.factorial / b^n,by positivity,fun s => ?_⟩
  have hi := Real.pow_div_factorial_le_exp (b*(1+|s|)) (by positivity) n
  rw [mul_pow,div_le_iff₀ hn] at hi
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← mul_div_assoc,
    le_div_iff₀ (pow_pos hb _),mul_comm _ (b^n),← mul_assoc,← Real.exp_add,
    show b*|s|+b=b*(1+|s|) by ring]
  exact hi

lemma strip (hd : 0 < δ) : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s| ≤ 1 / Real.sqrt h →
    h * |s| < δ := by
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
      |>.tendsto
  filter_upwards [small_one,ht.eventually (gt_mem_nhds hd)] with h hh hδ s hs
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs hh.1.le) ?_
  rw [← mul_div_assoc,mul_one,show h/Real.sqrt h=Real.sqrt h from
    (div_eq_iff (Real.sqrt_pos.mpr hh.1).ne').mpr (Real.mul_self_sqrt hh.1.le).symm]
  exact hδ

end Tangential.Wall.Expansion
