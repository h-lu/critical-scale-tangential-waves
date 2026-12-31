module
public import Proofs.TraceFull

/-! Mode regularity and normal decay. The exponential comparison is applied
to the square, so it also covers sign-changing excited eigenfunctions. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff
variable {V f : Line} {a : ℝ}

lemma bounded_of_limits (hc : Continuous f) (hl : Tendsto f atBot (𝓝 0))
    (hr : Tendsto f atTop (𝓝 0)) : ∃ C : ℝ, 0 < C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨u,hu⟩ := eventually_atBot.1 (hl.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  obtain ⟨v,hv⟩ := eventually_atTop.1 (hr.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := u) (b := v)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,by positivity,fun s => ?_⟩
  rcases le_total s u with h|h
  · exact le_max_of_le_right (hu s h).le
  rcases le_total v s with h'|h'
  · exact le_max_of_le_right (hv s h').le
  exact le_max_of_le_left (hC s ⟨h,h'⟩)

lemma Matched.normal_bound {U : Field} (hu : Matched U) : NormalBound U := by
  obtain ⟨B,hB⟩ := hu.growth
  have hb : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB (0,0))
  refine ⟨hu.1.continuous,1,zero_le_one,1+B,by positivity,fun _ x => ?_⟩
  rw [one_mul]
  have h := Real.one_le_exp_iff.mpr (abs_nonneg x.1)
  nlinarith [Real.add_one_le_exp |x.1|,hB x]

lemma Cells.Lines.lower_confines {c : Cells} (hc : c.Lines) : Confines c.lower := by
  simpa [Cells.w₀] using hc.deficit.confines hc.isUpper

namespace LineMode
variable (h : LineMode V a f)
include h

lemma smooth (hV : MatchedLine V) : ContDiff ℝ ∞ f := by
  have he : deriv (deriv f) = fun t => (2*V t-a)*f t := funext fun t => (h.dd t).deriv
  have hd : Differentiable ℝ f := fun x => (h.du x).differentiableAt
  have hd' : Differentiable ℝ (deriv f) := fun x => (h.dd x).differentiableAt
  have H : ∀ n : ℕ, ContDiff ℝ n f ∧ ContDiff ℝ n (deriv f) := by
    intro n
    induction n with
    | zero => simp [hd.continuous,hd'.continuous]
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,he]
      exact ⟨⟨hd,by simp,ih.2⟩,hd',by simp,((contDiff_const.mul
        (contDiff_infty.mp hV.smooth n)).sub contDiff_const).mul ih.1⟩
  exact contDiff_infty.mpr fun n => (H n).1

lemma decay (hV : Confines V) : NormalDecay (liftLine f) := by
  have hc := contDiff_line h.1
  obtain ⟨C,hC,hc'⟩ := bounded_of_limits h.1.continuous (h.limits_left hV).1 (h.limits hV).1
  obtain ⟨D,hD⟩ := hV.lower
  refine ⟨hc.continuous,fun b hb => ?_⟩
  let T := 2*b^2 + D+a
  let W := liftLine f
  have h0 (x : Pt) : (W*W) x ≤ C^2 := by
    simpa [W,liftLine,pow_two] using pow_le_pow_left₀ (abs_nonneg _) (hc' x.1) 2
  have h1 (x : Pt) (hx : T < |x.1|) : (2*b)^2 * (W*W) x ≤ lap (W*W) x := by
    rw [lap_mul hc hc,Pi.mul_apply]
    have h2 : lap W x = (2*V x.1-a)*W x := by rw [show W = _ from rfl,lap_line]; exact (h.dd _).deriv
    have h3 : (2*b)^2 ≤ 2*(2*V x.1-a) := by unfold T at hx; linarith [hD x.1]
    change _ ≤ lap W x*W x+W x*lap W x+2*(dx W x*dx W x+dy W x*dy W x)
    rw [h2]
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg (W x)),sq_nonneg (dx W x),
      sq_nonneg (dy W x)]
  have hc2 : ContDiff ℝ 2 (W*W) := hc.mul hc
  have he := exponential_comparison hc2 (by positivity) (by positivity) h0 h1
  refine ⟨C*Real.exp (b*T),by positivity,fun _ x => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  norm_num
  rw [show 2*(b*T) = 2*b*T by ring,show -(2*(b*|x.1|)) = -(2*b)*|x.1| by ring]
  simpa [sq,W] using he x

lemma lap_eq : lap (liftLine f) =
    ((fun _ : Pt => (2:ℝ))*liftLine V-(fun _ => a))*liftLine f := by
  ext x
  rw [lap_line]
  exact (h.dd x.1).deriv

lemma second_decay (hV : Confines V) (hm : MatchedLine V) :
    NormalDecay (liftLine (deriv (deriv f))) := by
  rw [← dx_line,← dx_line]
  have hh : dx (dx (liftLine f)) = lap (liftLine f) := by simp [lap]
  rw [hh,h.lap_eq]
  have hg := ((NormalBound.bounded continuous_const (B := |(2:ℝ)|)
    (fun _ => le_rfl)).mul hm.lift.normal_bound).sub
      (NormalBound.bounded continuous_const (B := |a|) (fun _ => le_rfl))
  exact ⟨hg.1.mul (h.decay hV).1,hg.2.mul_rapid (h.decay hV).2⟩

lemma first_decay (hV : Confines V) (hm : MatchedLine V) :
    NormalDecay (liftLine (deriv f)) := by
  have hs := contDiff_line (h.smooth hm)
  have hh : NormalDecay (lap (liftLine f)) := by rw [lap_line]; exact h.second_decay hV hm
  exact ⟨(dx_smooth hs).continuous,fun b hb =>
    (((h.decay hV).2 b hb).gradient (hh.2 b hb) (fun _ => hs)).1⟩

end LineMode
end Tangential

