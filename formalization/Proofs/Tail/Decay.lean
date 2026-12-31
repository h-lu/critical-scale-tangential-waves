module
public import Proofs.Tail.Green

/-! The squared source has strictly faster decay than the ground
state exponent. This extra margin controls all transverse modes. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology
variable {c : Cells} {φ : Line} {W : Field} {C b a z : ℝ}

namespace Cells.Lines
variable (hc : c.Lines) (hq : c.PulseStatement)
include hc hq

theorem end_margin :
    ∃ C b : ℝ, 0 < C ∧ c.μ < 2*b ∧ ∀ᶠ T in atTop, ∀ W, WaveEnd c T W →
      ∀ p : Pt, |p.2| ≤ T/2 → |W p| ≤ C * Real.exp (-b*|p.2|) := by
  obtain ⟨B,hB,hb⟩ := hc.isUpper.amplitude_cap
  obtain ⟨R,_,hr⟩ := hc.long_tail_cap hq
  let b := Real.sqrt (c.upper 0)
  have hpos : 0 < b := Real.sqrt_pos.mpr (hc.isUpper.pos _)
  refine ⟨2*B*Real.exp (b*R),b,by positivity,?_,?_⟩
  · have he := hc.eigenvalue_le
    rw [Cells.v₀] at he
    have hh : b^2 = c.upper 0 := Real.sq_sqrt (hc.isUpper.pos _).le
    nlinarith [hc.mu_pos]
  filter_upwards [hr] with T ht W hw p hp
  have h := hw.cell hq
  have hm (x : Pt) : swapField W x ≤ B := (h.bound _).trans (hb _ h)
  have he (x : Pt) (hx : R ≤ x.1) (hx' : x.1 ≤ T-R) :
      b^2 * swapField W x ≤ lap (swapField W) x := by
    have hs : c.upper 0 ≤ 2*c.upper x.2 - W (x.2,x.1) := by
      linarith only [hc.isUpper.minimum x.2,ht W hw x.2 x.1 hx hx']
    rw [show b^2 = c.upper 0 from Real.sq_sqrt (hc.isUpper.pos _).le,lap_swap,swapField]
    linarith only [h.1.2 (x.2,x.1),mul_le_mul_of_nonneg_right hs (h.2.2 (x.2,x.1)).le]
  have he' := strip_exponential (smooth_swap h.1.1) hB hpos hm he (|p.2|,p.1) hp
  rw [abs_of_pos (h.2.2 _)]
  change W (p.1,|p.2|) ≤ _ at he'
  rcases le_total 0 p.2 with hz|hz
  · rw [abs_of_nonneg hz] at he' ⊢
    exact he'
  rw [abs_of_nonpos hz] at he' ⊢
  rw [(hw.even hq) _ _] at he'
  exact he'

end Cells.Lines

namespace Tail

lemma mode_int (hc : c.Lines) (hm : LineMode c.upper a φ) : Integrable φ :=
  (hm.decay hc.isUpper.confines).slice 0

lemma source_bound (hi : Integrable φ)
    (h : ∀ s, |W (s,z)| ≤ C * Real.exp (-b*|z|)) :
    |source φ W z| ≤ C^2 * (∫ s, |φ s|) * Real.exp (-(2*b)*|z|) := by
  have he := norm_integral_le_of_norm_le (f:=fun s => W (s,z)^2*φ s)
    (hi.abs.const_mul ((C*Real.exp (-b*|z|))^2))
    (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      gcongr
      exact h s)
  rw [Real.norm_eq_abs,integral_const_mul,mul_pow,← Real.exp_nat_mul] at he
  refine he.trans_eq ?_
  push_cast
  ring_nf

lemma source_limit {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {G : α → Field} {T : α → ℝ} (hc : c.Lines) (hq : c.PulseStatement)
    (hG : ∀ᶠ i in l, Wave c.upper (G i) (T i)) (ht : Tendsto T l atTop)
    (hm : LineMode c.upper a φ) (z : ℝ) :
    Tendsto (fun i => source φ (G i) z) l (𝓝 (source φ c.Q z)) := by
  obtain ⟨A,_,ha⟩ := hc.isUpper.amplitude_cap
  refine tendsto_integral_filter_of_dominated_convergence _
    ?_ ?_ ((mode_int hc hm).abs.const_mul (A^2)) ?_
  · filter_upwards [hG] with i hw
    exact (((hw.1.normal_decay hc.isUpper).sq.prod (hm.decay hc.isUpper.confines)).slice
      z).aestronglyMeasurable
  · filter_upwards [hG] with i hw
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (hw.1.2.2 _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hw.1.2.2 _).le ((hw.1.bound _).trans (ha _ hw.1)) 2) (abs_nonneg _)
  filter_upwards with s
  exact ((hc.long_jet hq hG ht 0 (s,z)).pow 2).mul_const _

lemma weighted (hi : Integrable φ)
    (hw : ∀ s, |W (s,z)| ≤ C * Real.exp (-b*|z|)) {r : ℝ}
    (hr : r ≤ a*|z|) :
    ‖Real.exp r*source φ W z‖ ≤ C^2*(∫ s, |φ s|)*Real.exp (-(2*b-a)*|z|) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (source_bound hi hw) (Real.exp_pos r).le).trans
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (mul_nonneg (sq_nonneg _) (integral_nonneg fun s => abs_nonneg _))

theorem CQ_pos (hc : c.Lines) (hq : c.PulseStatement) : 0 < c.CQ := by
  have h := ((hq.2.1 _).mpr rfl).1.1
  have hp (t : ℝ) := mul_pos (Real.exp_pos (c.μ*t)) (source_pos hc h t)
  have hd : Continuous (fun t => Real.exp (c.μ*t)*source c.φplus c.Q t) :=
    Continuous.mul (by fun_prop) (source_cont hc hc.upper_mode.1 h)
  refine div_pos (integral_pos_of_integrable_nonneg_ne_zero hd ?_
    (fun t => (hp t).le) (x:=0) (hp _).ne') (mul_pos (by norm_num) hc.mu_pos)
  obtain ⟨C,b,_,hb,he⟩ := hc.end_margin hq
  refine ((exp_abs_int (sub_pos.mpr hb)).const_mul
    (C^2*(∫ s, |c.φplus s|))).mono' hd.aestronglyMeasurable ?_
  filter_upwards with t
  obtain ⟨T,hT,hh⟩ := (he.and (eventually_ge_atTop (2*|t|))).exists
  exact weighted (mode_int hc hc.upper_mode.1) (fun s => hT _ (.inr rfl)
    (s,t) (by change |t| ≤ T/2; linarith)) (mul_le_mul_of_nonneg_left (le_abs_self t) hc.mu_pos.le)

end Tail
end Tangential
