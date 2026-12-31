module
public import Proofs.ModeChart.Gradient

/-! The moving tube window in the fast variables (normal, tangential). -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

variable (P : Layer.Patch g)

def pair (h y : ℝ) (p : Pt) : Pt := (y+h*p.2,p.1)
def slide (h y : ℝ) (r : Field) : Field := r ∘ pair h y
def windowed (P : Layer.Patch g) (h y S : ℝ) (f : Field) : Field :=
  slide h y (g.tubeField h (localized P S f))

lemma smooth_slide {r : Field} (hr : ContDiff ℝ ∞ r) (h y : ℝ) :
    ContDiff ℝ ∞ (slide h y r) :=
  hr.comp ((contDiff_const.add (contDiff_const.mul contDiff_snd)).prodMk contDiff_fst)

lemma normal (h y : ℝ) (r : Field) : dx (slide h y r) = slide h y (dy r) := rfl

lemma tangent {r : Field} (hr : ContDiff ℝ ∞ r) (h y : ℝ) :
    dy (slide h y r) = h • slide h y (dx r) := by
  funext p
  have ht : HasDerivAt (fun t => y+h*t) h p.2 := by
    simpa using ((hasDerivAt_id' p.2).const_mul h).const_add y
  exact ((slice_x (hr.differentiable (by simp)) (pair h y p)).comp p.2 ht).deriv.trans (mul_comm ..)

lemma twice {r : Field} (hr : ContDiff ℝ ∞ r) (h y : ℝ) :
    dy (dy (slide h y r)) = h^2 • slide h y (dx (dx r)) := by
  rw [tangent hr,dy_smul,tangent (dx_smooth hr),smul_smul,sq]

lemma window_value (hp : pair h y p ∈ cover g h) (S : ℝ) (f : Field) :
    windowed P h y S f p = S*g.tubeField h f (pair h y p) :=
  congrArg (S * ·) (ModePeak.germ P hp f).eq_of_nhds

namespace Sample
variable (v : Sample g h V f b y S)
include v

lemma tube_smooth : ContDiff ℝ ∞ (g.tubeField h (localized P S f)) :=
  (v.smooth P).comp (chart_smooth P.geo h)

lemma window_smooth : ContDiff ℝ ∞ (windowed P h y S f) :=
  smooth_slide (v.tube_smooth P) _ _

lemma derivatives (p : Pt) :
    dx (windowed P h y S f) p =
      h * fderiv ℝ (localized P S f) (chart g h (pair h y p)) (g.normal (y+h*p.2)) ∧
    dy (windowed P h y S f) p =
      factor g h (pair h y p) *
        (h * fderiv ℝ (localized P S f) (chart g h (pair h y p)) (deriv g.γ (y+h*p.2))) := by
  constructor
  · exact TubeLap.first_y P.geo (v.smooth P) h (pair h y p)
  rw [windowed,tangent (v.tube_smooth P),Pi.smul_apply,smul_eq_mul,slide,
    Function.comp_apply,TubeLap.first_x P.geo (v.smooth P),mul_left_comm]
  rfl

lemma jet (hD : 0 < D) (hn : Near g h D 1) (hp : |h*p.1| ≤ g.r₀/4) (ht : |p.2| ≤ A) :
    |windowed P h y S f p| ≤ amplitude b D A p.1 ∧
    |dx (windowed P h y S f) p| ≤ 4*price b D A p.1 ∧
    |dy (windowed P h y S f) p| ≤ 4*price b D A p.1 := by
  have hh := v.reg.step.pos
  have hc : pair h y p ∈ cover g h :=
    show |h*p.1| < g.r₀ from hp.trans_lt (by linarith [P.geo.tubular.1])
  have ha : |(pair h y p).1-y| ≤ h*A := by
    rw [pair,add_sub_cancel_left,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ht hh.le
  have hb := (v.ball P hn (p:=pair h y p) hp ha (x:=chart g h (pair h y p))
    (by rw [dist_self]; positivity)).1
  have hd := v.gradient P hD hn (p:=pair h y p) hp ha (P.geo.frame.n_unit (y+h*p.2))
  have he := v.gradient P hD hn (p:=pair h y p) hp ha (P.geo.unit (y+h*p.2))
  rw [(v.derivatives P p).1,(v.derivatives P p).2,abs_mul (factor ..)]
  refine ⟨hb,hd.trans ?_,(mul_le_mul (factor_abs P.geo hc) he (abs_nonneg _)
    (by norm_num)).trans_eq ?_⟩
  · have h := (abs_nonneg _).trans hd
    change 2*price b D A p.1 ≤ _
    change 0 ≤ 2*price b D A p.1 at h
    linarith
  change 2*(2*price b D A p.1) = _
  ring

end Sample

end Tangential.ModeChart
