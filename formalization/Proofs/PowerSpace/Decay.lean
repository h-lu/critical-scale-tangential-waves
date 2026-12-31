module
public import Proofs.PowerSpace.Estimate

/-! Choose the number of powers proportional to the logarithm of the window length. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

variable {N : ℕ} {X Y : ℕ → M} {S₀ : Submodule ℝ M} {B : ℝ}

variable {C : ℝ} {u : ℕ}

lemma vanishing_endpoint (C : ℝ) (hr : 0 ≤ r) (hu : r^u * 3 < 1) :
    Tendsto (fun l => r^(u*l) * budget C (u*l) l) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hu
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu
  have hh := (h₁.const_mul (C*u)).add (h₂.const_mul (2*C))
  rw [mul_zero,mul_zero,add_zero] at hh
  refine hh.congr fun l => ?_
  rw [budget,pow_mul,mul_pow]
  push_cast
  ring

lemma vanishing_loss (C : ℝ) (u : ℕ) :
    Tendsto (fun l : ℕ => ((u*l:ℕ):ℝ)*loss C (u*l) l) atTop (𝓝 0) := by
  have ht : (3/4:ℝ) < 1 := by norm_num
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) ht
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) ht
  have hh := (h₁.const_mul (2*C*u)).add (h₂.const_mul (C*u^2))
  rw [mul_zero,mul_zero,add_zero] at hh
  refine hh.congr fun l => ?_
  rw [loss,budget,div_pow]
  push_cast
  ring

theorem vanishing (e : Prepared m A k d a b r S₀) (C : ℝ) :
    ∃ u : ℕ, Tendsto (fun l => estimate k d a b r (u*l)
      (loss C (u*l) l) (budget C (u*l) l)) atTop (𝓝 0) := by
  have ha := e.shift.trans e.high
  have hd := e.positive.trans e.low
  have hx := div_nonneg e.shift.le ha.le
  have hy := div_nonneg e.positive.le hd.le
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one hx ((div_lt_one ha).mpr e.high)).mul_const 3
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hy ((div_lt_one hd).mpr e.low)).mul_const 3
  rw [zero_mul] at hs ht
  obtain ⟨u,h₁,h₂⟩ := ((hs.eventually (gt_mem_nhds zero_lt_one)).and
    (ht.eventually (gt_mem_nhds zero_lt_one))).exists
  have hF := (vanishing_endpoint C hx h₁).add (vanishing_loss C u)
  have hG := (vanishing_endpoint C hy h₂).add
    (((vanishing_loss C u).mul_const (√b)).div_const d)
  have hh := ((hG.add hF).const_mul r).add hF
  simp only [zero_add,zero_mul,zero_div,mul_zero] at hh
  refine ⟨u,hh.congr fun l => ?_⟩
  dsimp only [estimate]
  ring

theorem exclude (e : Prepared m A k d a b r S₀) (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ l in atTop, ∀ N, ∃ X Y,
      Chain m A k d S₀ N X Y (loss C N l) (budget C N l) ∧ δ ≤ length m (X 0)) :
    False := by
  obtain ⟨u,hu⟩ := vanishing e C
  obtain ⟨l,h₁,h₂⟩ := (h.and (hu.eventually (gt_mem_nhds hδ))).exists
  obtain ⟨X,Y,hX,hY⟩ := h₁ (u*l)
  exact (not_le.mpr h₂) (hY.trans (estimate_length e hX (loss_pos hC _ _).le))

end Tangential.PowerSpace
