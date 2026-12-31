module
public import Proofs.ForcedPeak.Control

/-! Interior derivative estimates with a normalized residual, including the strip tails. -/
@[expose] public noncomputable section
namespace Tangential.ForcedPeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModePeak ModeDecay TubeMeasure ModeBounds Wall

variable {g : Geometry} {h c C a L K M D S t ε m y : ℝ}
  {f V : Field} {p q : Pt} {T : Line}

variable {b : ModePeak.Bounds L}

open ModeChart
variable {x : Pt} {A : ℝ} (P : Layer.Patch g)


namespace Control
variable (v : Control g h V f b y S)
include v

lemma gradient (hD : 0 < D) (hn : Near g h D 1)
    (hp : |h*p.2| ≤ g.r₀/4) (ht : |p.1-y| ≤ h*A) {u : Pt} (hu : mag u = 1) :
    |h * fderiv ℝ (localized P S f) (chart g h p) u| ≤ 2*price b D A p.2 := by
  have hs := c2 (v.smooth P)
  have h₁ := hs.differentiable (by simp)
  let z := chart g h p
  have hb (w : Pt) (hw : dist w 0 ≤ 1) : dist (Blowup.move z h w) z ≤ h*1 := by
    rw [dist_zero_right] at hw
    rw [Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos v.step.pos]
    exact mul_le_mul_of_nonneg_left hw v.step.pos.le
  have he := ModeCompact.derivative_bound (p:=0) (Blowup.lens_smooth hs z h)
    (show 0 < amplitude b D A p.2 from exp_pos _) (expense_pos b hD p.2).le
    (fun w hw => by
      rw [Blowup.lens_lap hs]
      exact v.ball P hn hp ht (hb w hw))
  rw [Blowup.lens_x h₁,Blowup.lens_y h₁] at he
  simp only [Blowup.lens,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Blowup.move,
    smul_zero,add_zero] at he
  exact gradient_le h₁ he.1 he.2 hu

lemma tube_smooth : ContDiff ℝ ∞ (g.tubeField h (localized P S f)) :=
  (v.smooth P).comp (chart_smooth P.geo h)

lemma window_smooth : ContDiff ℝ ∞ (windowed P h y S f) :=
  smooth_slide (v.tube_smooth P) _ _

lemma derivatives (p : Pt) :
    dx (windowed P h y S f) p =
      h * fderiv ℝ (localized P S f) (chart g h (ModeChart.pair h y p)) (g.normal (y+h*p.2)) ∧
    dy (windowed P h y S f) p =
      factor g h (ModeChart.pair h y p) *
        (h * fderiv ℝ (localized P S f) (chart g h (ModeChart.pair h y p)) (deriv g.γ (y+h*p.2))) := by
  constructor
  · exact TubeLap.first_y P.geo (v.smooth P) h (ModeChart.pair h y p)
  rw [windowed,tangent (v.tube_smooth P),Pi.smul_apply,smul_eq_mul,slide,
    Function.comp_apply,TubeLap.first_x P.geo (v.smooth P),mul_left_comm]
  rfl

lemma jet (hD : 0 < D) (hn : Near g h D 1) (hp : |h*p.1| ≤ g.r₀/4) (ht : |p.2| ≤ A) :
    |windowed P h y S f p| ≤ amplitude b D A p.1 ∧
    |dx (windowed P h y S f) p| ≤ 4*price b D A p.1 ∧
    |dy (windowed P h y S f) p| ≤ 4*price b D A p.1 := by
  have hh := v.step.pos
  have hc : ModeChart.pair h y p ∈ cover g h :=
    show |h*p.1| < g.r₀ from hp.trans_lt (by linarith [P.geo.tubular.1])
  have ha : |(ModeChart.pair h y p).1-y| ≤ h*A := by
    rw [ModeChart.pair,add_sub_cancel_left,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ht hh.le
  have hb := (v.ball P hn (p:=ModeChart.pair h y p) hp ha (x:=chart g h (ModeChart.pair h y p))
    (by rw [dist_self]; positivity)).1
  have hd := v.gradient P hD hn (p:=ModeChart.pair h y p) hp ha (P.geo.frame.n_unit (y+h*p.2))
  have he := v.gradient P hD hn (p:=ModeChart.pair h y p) hp ha (P.geo.unit (y+h*p.2))
  rw [(v.derivatives P p).1,(v.derivatives P p).2,abs_mul (factor ..)]
  refine ⟨hb,hd.trans ?_,(mul_le_mul (factor_abs P.geo hc) he (abs_nonneg _)
    (by norm_num)).trans_eq ?_⟩
  · have h := (abs_nonneg _).trans hd
    change 2*price b D A p.1 ≤ _
    change 0 ≤ 2*price b D A p.1 at h
    linarith
  change 2*(2*price b D A p.1) = _
  ring

end Control

theorem guard (b : Bounds L) (A : ℝ) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {V f y S}, Control g h V f b y S →
      ∀ p : Pt, |h*p.1| ≤ g.r₀/4 → |p.2| ≤ A →
        Guard (windowed P h y S f) p (M*exp (-(b.a/2)*|p.1|)) := by
  obtain ⟨D,hD,hn⟩ := near P.geo one_pos
  obtain ⟨M,hM,he⟩ := price_bound b hD A
  refine ⟨M,hM,?_⟩
  filter_upwards [hn] with h ht V f y S v p hp hy
  obtain ⟨h₁,h₂,h₃⟩ := v.jet P hD ht hp hy
  exact ⟨h₁.trans (he _).1,h₂.trans (he _).2,h₃.trans (he _).2⟩

end Tangential.ForcedPeak
