module
public import Proofs.Band.Limit

/-! The complex gap and its conjugate supply the two powers of
the distance to the periodic multiplier in the current identity. -/
public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Tail Floquet Twist Real
open scoped Topology ComplexConjugate
variable {c : Cells} {T β a : ℝ} {W : Field} {v : CField}

lemma weight_factor (c : Cells) (T : ℝ) (hb : ¬IntegerTwist β) :
    (↑(width c T β ^2 * amp c T) : ℂ)*weight c T β = conj (gap β) := by
  have ha : (amp c T : ℂ) ≠ 0 := by exact_mod_cast (amp_pos c T).ne'
  have hd := gap_nonzero hb
  apply mul_left_cancel₀ hd
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,weight,width]
  push_cast
  field_simp

lemma Mode.end_real (h : Mode c T β a W v) (hb : ¬IntegerTwist β) (s : ℝ) :
    (v (s,T/2)).re - (v (s,-(T/2))).re =
      width c T β ^2 * amp c T * (weight c T β*v (s,T/2)).re := by
  have hm : conj (multiplier β) * multiplier β = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_mul,one_pow,Complex.ofReal_one]
  have he (x : ℝ) (y : ℂ) : (↑x*y).re = x*y.re := by simp
  rw [← he,← mul_assoc,weight_factor _ _ hb,gap,map_sub,map_one,
    sub_mul,one_mul,Complex.sub_re,end_eq h.eq.2.1,← mul_assoc,hm,one_mul]

lemma Mode.scaled (h : Mode c T β a W v) (hc : c.Lines) (hb : ¬IntegerTwist β) :
    a / width c T β ^2 * overlap T W v =
      (∫ s, test c T β W v (s,T/2)*trace c T (dy (dy W)) s)/2 := by
  have hd := width_pos c T hb
  rw [div_mul_eq_mul_div,h.identity hc,← integral_div,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [h.test_end,h.end_real hb,trace]
  field_simp

namespace Family
variable (r : Family c)
lemma pair_limit : Tendsto (fun n => ∫ s, r.H n (s,r.T n/2)*r.g n s) atTop
    (𝓝 (-4*c.μ^3*c.CQ^2)) := by
  obtain ⟨M,_,hm⟩ := r.H_bound
  obtain ⟨_,_,B,_,_,_,_,_,hb⟩ := trace_bounds r.lines r.pulse r.waves r.top
  let X (n : ℕ) : Line := fun s => r.H n (s,r.T n/2)
  let a := c.μ^2*(2*c.CQ)
  have hx : ∀ᶠ n in atTop, Continuous (X n) ∧ ∀ s, |X n s| ≤ M := by
    filter_upwards [hm] with n hn
    exact ⟨(r.core n).smooth.continuous.comp (continuous_id.prodMk continuous_const),
      fun s => hn _ (r.end_point n s)⟩
  have hp := Tangent.pairing (X:=X) (Y:=r.g) (B:=B)
    ((mode_int r.lines r.lines.upper_mode.1).const_mul a)
    hx (hb.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) (accel_limit r.lines r.pulse r.waves r.top)
  have hd := hp.add (r.p_limit.const_mul a)
  rw [show 0+a*(-2*c.μ*c.CQ) = -4*c.μ^3*c.CQ^2 by unfold a; ring] at hd
  apply hd.congr
  intro n
  have he : (∫ s, X n s * (a*c.φplus s)) = a*r.p n (r.T n/2) := by
    simp_rw [mul_left_comm (X n _) a,integral_const_mul]
    rfl
  simp only [he,sub_add_cancel]
  rfl

lemma scaled_limit : Tendsto (fun n => r.a n / r.d n ^ 2) atTop
    (𝓝 (-(2*c.μ^3*c.CQ^2/c.Mz))) := by
  have hm := r.lines.Mz_pos r.pulse
  have hh := (r.pair_limit.div_const 2).div r.overlap_limit hm.ne'
  rw [show -4*c.μ^3*c.CQ^2/2/c.Mz = -(2*c.μ^3*c.CQ^2/c.Mz) by ring] at hh
  apply hh.congr'
  filter_upwards [r.overlap_limit.eventually (lt_mem_nhds hm)] with n hn
  change _ / 2 / r.I n = _
  unfold g H
  rw [← (r.mode n).scaled r.lines (r.twist n)]
  exact mul_div_cancel_right₀ _ (ne_of_gt hn)

end Family
end Tangential.Band
