module
public import Proofs.Nodal.Polarity

/-! Scalar stationary observations are exact reflection sections, including
on solutions for which no pointwise monotonicity is assumed. -/
public noncomputable section
namespace Tangential
open Set Filter Data MeasureTheory
open scoped Topology
variable {T a : ℝ} {W w : Field} {c : Cells}

lemma Cells.NormalizedDeficit.symmetry (hw : c.NormalizedDeficit w)
    (hc : c.Lines) (hr : c.RankBounds) (hz : deriv (average w) a = 0) : EvenZ (Tangential.shift w a) := by
  have ha := hw.shift a
  have hd := (average_deriv (hw.reg hc le_rfl) a).differentiableAt.hasDerivAt
  rw [hz] at hd
  have hv : HasDerivAt (average (Tangential.shift w a)) 0 0 := by
    have hh : HasDerivAt (fun t : ℝ => t+a) 1 0 := (hasDerivAt_id' _).add_const _
    have he : HasDerivAt (average w) 0 ((0:ℝ)+a) := by rwa [zero_add]
    simpa only [zero_mul] using! he.comp 0 hh
  have hu : HasDerivAt (average (rev (Tangential.shift w a))) 0 0 := by
    have he : HasDerivAt (average (Tangential.shift w a)) 0 (-0) := by rwa [neg_zero]
    simpa only [zero_mul] using! he.comp 0 (hasDerivAt_id' 0).neg
  obtain ⟨_,_,h⟩ := hc.two_data hr
  have he := (h _ _ (rev_norm ha) ha 0).2 (by simp [average,rev]) (hu.deriv.trans hv.deriv.symm)
  exact fun s z => congrFun he (s,z)

lemma Cells.Lines.reflect (hc : c.Lines) (hr : c.RankBounds)
    (hw : PositiveCell c.upper W) (hz : deriv (average (c.normalized W)) a = 0) :
    EvenZ (shift W (a / Real.sqrt c.v₀)) := by
  have he := (hc.normalized hw).symmetry hc hr hz
  rw [← hc.unscale_normalized W,← hc.unscale_shift]
  intro s z
  simp only [unscale,Pi.smul_apply,dilate,mul_neg,he _ _]

lemma Cells.Lines.normal_period (hc : c.Lines) (hp : Period W T) :
    Period (c.normalized W) (T*Real.sqrt c.v₀) := by
  have hr := (Real.sqrt_pos.mpr hc.v₀_pos).ne'
  funext x
  simp only [shift,Cells.normalized,add_div,mul_div_cancel_right₀ _ hr]
  exact congrArg (· / c.v₀) (congrFun hp (x.1/Real.sqrt c.v₀,x.2/Real.sqrt c.v₀))

lemma Period.average (hp : Period W T) : Function.Periodic (Tangential.average W) T := by
  intro z
  exact integral_congr_ae (Eventually.of_forall fun s =>
    congrArg (Real.sqrt ((6/5)/tau) * gaussian (6/5) s * ·) (congrFun hp (s,z)))

lemma Cells.Lines.axis (hc : c.Lines) (hr : c.RankBounds)
    (hw : PositiveCell c.upper W) (ha : Allowed (some T) W) :
    ∃ a : ℝ, EvenZ (shift W a) := by
  have hp := (hc.normal_period ha.2).average 0
  rw [zero_add] at hp
  have hd : Continuous (average (c.normalized W)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (average_deriv ((hc.normalized hw).reg hc le_rfl) z).continuousAt
  obtain ⟨a,_,hz⟩ := exists_deriv_eq_zero (mul_pos ha.1 (Real.sqrt_pos.mpr hc.v₀_pos))
    hd.continuousOn hp.symm
  exact ⟨_,hc.reflect hr hw hz⟩

lemma EvenZ.shift_half (he : EvenZ W) (hp : Period W T) : EvenZ (shift W (T/2)) := by
  intro s z
  have hh := congrFun hp (s,-(z+T/2))
  simpa only [shift,show -(z+T/2)+T = -z+T/2 by ring,he _ _] using hh

lemma Varies.rotate (h : Varies W) (a : ℝ) : Varies (shift W a) := by
  obtain ⟨s,z,t,h⟩ := h
  exact ⟨s,z-a,t-a,by simpa [shift] using h⟩

end Tangential

