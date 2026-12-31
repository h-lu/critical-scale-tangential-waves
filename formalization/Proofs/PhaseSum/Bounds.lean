module
public import Proofs.PhaseSum.Major

/-! Bounds for the divided series and for the small-parameter derivative, in full Fréchet norms. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSum
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {σ : E → ℝ} {F : ℕ → E → ℝ} {x : E}
  {ζ v : Line} {ε : ℕ → ℝ} {i j k m n : ℕ} {δ a C r t : ℝ}

lemma Major.bound {V : ℕ → Line} (h : Major U σ F V k a)
    (hf : Coefficients U σ F) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∀ N : ℕ, ∀ x ∈ U,
      exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (fun y =>
        ∑ i ∈ Finset.range N, V i t * F i y) x‖ ≤ C := by
  obtain ⟨B,hB,hn,hb⟩ := h
  refine ⟨(∑' i, B i)+1,add_pos_of_nonneg_of_pos (tsum_nonneg hn) one_pos,
    fun t N x hx => ?_⟩
  have hc (i : ℕ) : ContDiffAt ℝ k (F i) x := (hf.reg i x hx).of_le (by simp)
  have hd : ∀ i ∈ Finset.range N, ContDiffAt ℝ k (V i t • F i) x :=
    fun i _ => (hc i).const_smul (V i t)
  change exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (fun z => ∑ i ∈ Finset.range N, (V i t • F i) z) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hd]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine le_add_of_le_of_nonneg (le_trans (Finset.sum_le_sum ?_)
    (hB.sum_le_tsum (Finset.range N) (fun i _ => hn i))) zero_le_one
  intro i _
  rw [iteratedFDeriv_const_smul_apply (hc i),norm_smul,Real.norm_eq_abs,mul_left_comm]
  exact hb i t x hx

namespace Ready
variable (h : Ready U σ F ζ ε)
include h

lemma smooth (m : ℕ) (ht : 0 < t) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (series ζ ε F m t) x :=
  (h.radii.smooth (fun i => h.reg i _ hx) m ht).comp x
    (f:=fun y => (t,y)) (by fun_prop)

lemma uniform (m k : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    ∀ x ∈ U, exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (series ζ ε F m t) x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := (h.tails m k ha).bound h.toCoefficients
  refine ⟨C,hC,fun t ht x hx => ?_⟩
  obtain ⟨N,hN⟩ := h.radii.finite F m ht
  rw [funext hN.self_of_nhds]
  exact hb t N x hx

lemma derivative (k : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    ∀ x ∈ U, exp (a*|σ x|) * ‖iteratedFDeriv ℝ k
      (fun y => deriv (fun r => series ζ ε F 0 r y) t) x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := (h.derivatives k ha).bound h.toCoefficients
  refine ⟨C,hC,fun t ht x hx => ?_⟩
  obtain ⟨N,hN⟩ := h.radii.finite F 0 ht
  have he (y : E) : deriv (fun r => series ζ ε F 0 r y) t =
      ∑ i ∈ Finset.range N, deriv (piece ζ ε 0 i) t * F i y := by
    have hd : ∀ i ∈ Finset.range N, HasDerivAt (fun r => piece ζ ε 0 i r * F i y)
        (deriv (piece ζ ε 0 i) t * F i y) t :=
      fun i _ => (((piece_smooth h.radii.cut ε 0 i).differentiable (by simp) t).hasDerivAt.mul_const _)
    exact ((HasDerivAt.fun_sum hd).congr_of_eventuallyEq
      (hN.mono fun _ hh => hh y)).deriv
  rw [funext he]
  exact hb t N x hx

lemma remainder (n k : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ U,
      exp (a*|σ x|) * ‖iteratedFDeriv ℝ k (fun y => series ζ ε F 0 t y -
        ∑ i ∈ Finset.range n, t^i * F i y) x‖ ≤ C * t^n := by
  obtain ⟨C,hC,hb⟩ := h.uniform n k ha
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (h.radii.expansion F n)] with t ht he x hx
  change 0 < t at ht
  have hh : (fun y => series ζ ε F 0 t y - ∑ i ∈ Finset.range n, t^i * F i y) =
      t^n • series ζ ε F n t := by
    funext y
    rw [he,add_sub_cancel_left]
    rfl
  rw [hh,iteratedFDeriv_const_smul_apply ((h.smooth n ht hx).of_le (by simp)),
    norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _),mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ ht _ hx) (by positivity)

end Ready

end Tangential.PhaseSum
