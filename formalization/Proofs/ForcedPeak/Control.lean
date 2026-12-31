module
public import Proofs.ForcedPeak.Select

/-! Bounds for an approximate solution after normalization at its marked peak. -/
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


structure Control (g : Geometry) (h : ℝ) (V f : Field) {L : ℝ} (b : Bounds L)
    (y S : ℝ) : Prop where
  step : Step g h
  reg : ContDiffOn ℝ ∞ f g.closed
  walls : Walls g h V b.c b.C
  amp : ∀ {q : Pt} {t : ℝ}, q.2 ∈ core g h → |q.1-y| ≤ h*t →
    |S*g.tubeField h f q| ≤ exp (L*t+b.a*(b.B-|q.2|))
  residual : ∀ {q}, q ∈ cover g h →
    |S * TubeLap.op h V f (chart g h q)| ≤ b.K*exp (-b.a*|q.2|)

lemma Marked.control (r : Marked g h V f b T m K ε p) :
    Control g h V f b p.1 (height g h f p)⁻¹ :=
  ⟨r.step,r.trial.smooth,r.trial.walls,r.amp,fun {_} hq =>
    (r.force hq).trans (mul_le_mul_of_nonneg_right r.small.2 (exp_pos _).le)⟩

namespace Control
variable (v : Control g h V f b y S)
include v

lemma smooth : ContDiff ℝ ∞ (localized P S f) :=
  (P.mul_smooth v.reg).smooth.const_smul S

lemma ball (hn : Near g h D K) (hp : |h*p.2| ≤ g.r₀/4) (ht : |p.1-y| ≤ h*A)
    (hx : dist x (chart g h p) ≤ h*K) :
    |localized P S f x| ≤ amplitude b D A p.2 ∧
    |h^2 * lap (localized P S f) x| ≤ expense b D p.2 * amplitude b D A p.2 := by
  obtain ⟨q,hq,rfl,h₁,h₂⟩ := hn p hp x hx
  have he : q ∈ cover g h := core_mem v.step.geo hq q.1
  have hy : |q.1-y| ≤ h*(A+D) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp h₁]
  have hs : |q.2| ≤ |p.2|+D := by linarith only [h₂,abs_sub_abs_le_abs_sub q.2 p.2]
  have hz : b.a*(b.B-|q.2|) ≤ b.a*(b.B+D-|p.2|) := by
    apply mul_le_mul_of_nonneg_left _ b.apos.le
    rw [abs_sub_comm] at h₂
    linarith only [h₂,abs_sub_abs_le_abs_sub p.2 q.2]
  have ha : |S*g.tubeField h f q| ≤ amplitude b D A p.2 :=
    (v.amp hq hy).trans (exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b.Lpos.le) hz))
  have h₀ : 0 ≤ A+D := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hy) v.step.pos
  have hF : |S * TubeLap.op h V f (chart g h q)| ≤ b.K*amplitude b D A p.2 := by
    apply (v.residual he).trans
    apply mul_le_mul_of_nonneg_left _ b.Kpos.le
    apply exp_le_exp.mpr
    exact le_add_of_nonneg_of_le (mul_nonneg b.Lpos.le (by linarith)) (le_trans
      (by linarith only [mul_pos b.apos b.Bpos]) hz)
  have hv := (v.walls.upper q he).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) b.Cpos.le)
  have hl := ModePeak.germ P he f
  rw [localized,Pi.smul_apply,smul_eq_mul,hl.eq_of_nhds,lap_smul,Pi.smul_apply,smul_eq_mul,
    local_lap hl]
  refine ⟨ha,?_⟩
  rw [show h^2 * (S * lap f (chart g h q)) =
    V (chart g h q) * (S*g.tubeField h f q) - S * TubeLap.op h V f (chart g h q)
    by rw [TubeLap.op,show g.tubeField h f q = f (chart g h q) from rfl]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,expense,add_mul]
  exact add_le_add (mul_le_mul hv ha (abs_nonneg _) ((abs_nonneg _).trans hv)) hF

end Control

end Tangential.ForcedPeak
