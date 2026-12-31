module
public import Proofs.Band.Current

/-! The Wronskian supplies the second factor of the multiplier
distance. This estimate precedes any division by the small level. -/
public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist Tail Real
open scoped Topology
variable {c : Cells} {W : Field} {T β a B K : ℝ} {v : CField}

lemma Mode.jump_le (h : Mode c T β a W v) (s : ℝ) :
    |(v (s,T/2)).re - (v (s,-(T/2))).re| ≤ ‖gap β‖ * ‖defect W v (s,T/2)‖ := by
  rw [h.boundary_value,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  rw [end_eq h.eq.2.1,norm_mul,unit_mul,one_mul]
  rw [show multiplier β*v (s,-(T/2)) - v (s,-(T/2)) = -gap β*v (s,-(T/2)) by
    unfold gap; ring,norm_mul,norm_neg]

lemma Mode.product_bound (h : Mode c T β a W v) (hc : c.Lines)
    (hg : ∀ s, |trace c T (dy (dy W)) s| ≤ B*exp (-1*|s|))
    (hk : ∀ s, ‖defect W v (s,T/2)‖ ≤ K) :
    |a| * |overlap T W v| ≤ width c T β * K * (B*∫ s, exp (-1*|s|)) := by
  rw [← abs_mul,h.identity hc,← Real.norm_eq_abs,← integral_const_mul,← integral_const_mul]
  refine norm_integral_le_of_norm_le (((exp_abs_int one_pos).const_mul B).const_mul _) ?_
  filter_upwards with s
  have ha := amp_pos c T
  have hd := hg s
  rw [trace,abs_mul,abs_of_pos ha] at hd
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul_of_nonneg_right ((h.jump_le s).trans
    (mul_le_mul_of_nonneg_left (hk s) (norm_nonneg _))) (abs_nonneg _)).trans
  have hK := (norm_nonneg _).trans (hk s)
  unfold width
  apply le_trans _ (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ‖gap β‖/amp c T*K by positivity))
  exact le_of_eq (by field_simp)

namespace Family
variable (r : Family c)

lemma end_point (n : ℕ) (s : ℝ) : (s,r.T n/2) ∈ window (r.T n) :=
  (abs_of_pos (half_pos (r.wave n).2.1)).le

lemma quadratic : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |r.a n| ≤ C * (r.d n)^2 := by
  obtain ⟨M,B,ε,hM,hB,he,hh⟩ := r.preliminary
  obtain ⟨G,hG,hg⟩ := r.g_bound
  let L := G * ∫ s, exp (-1*|s|)
  have hL : 0 ≤ L := mul_nonneg hG.le (integral_nonneg fun _ => (exp_pos _).le)
  have hp := r.lines.Mz_pos r.pulse
  let m := c.Mz/2
  have hm : 0 < m := half_pos hp
  have hsmall := (r.d_zero.mul_const M).mul_const L
  rw [zero_mul,zero_mul] at hsmall
  let C := 2*B*L/(m*ε)
  refine ⟨C+1,by unfold C; positivity,?_⟩
  filter_upwards [hh,hg,r.overlap_limit.eventually (le_mem_nhds (half_lt_self hp)),
    hsmall.eventually (ge_mem_nhds (half_pos (mul_pos hm he)))]
    with n hn hg' hi hd
  have hk (s) : ‖r.error n (s,r.T n/2)‖ ≤ (|r.a n| * M + r.d n * B)/ε := by
    rw [le_div_iff₀ he,mul_comm]
    exact hn.2 _ (r.end_point n s)
  have hj : |r.a n| * |r.I n| ≤ r.d n * ((|r.a n| * M + r.d n * B)/ε) * L :=
    (r.mode n).product_bound r.lines hg' hk
  have h₁ := (mul_le_mul_of_nonneg_left
    (show m ≤ |r.I n| from hi.trans (le_abs_self _)) (abs_nonneg _)).trans hj
  have h₂ := mul_le_mul_of_nonneg_right h₁ he.le
  rw [show r.d n * ((|r.a n| * M + r.d n * B)/ε) * L * ε =
    r.d n * (|r.a n| * M + r.d n * B) * L by field_simp] at h₂
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  change |r.a n| ≤ C * _
  rw [show C = _ from rfl,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hm he)]
  linarith only [h₂,mul_le_mul_of_nonneg_right hd (abs_nonneg (r.a n))]

lemma error_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    size (r.T n) (r.error n) (C*r.d n) := by
  obtain ⟨M,B,ε,hM,hB,he,hh⟩ := r.preliminary
  obtain ⟨C,hC,hc⟩ := r.quadratic
  refine ⟨(C*M+B)/ε,by positivity,?_⟩
  filter_upwards [hh,hc,r.d_zero.eventually (ge_mem_nhds one_pos)] with n hn ha hd p hp
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
  apply (hn.2 p hp).trans
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_of_le_one (r.d_pos n).le hd (by decide : (2:ℕ) ≠ 0)) hC.le
  linarith only [mul_le_mul_of_nonneg_right (ha.trans h₁) hM.le]

end Family
end Tangential.Band
