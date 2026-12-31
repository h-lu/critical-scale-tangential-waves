module
public import Proofs.ModePeak.Collar

/-! Window bounds for the mode and its source relative to the signed height at the chosen point. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

variable {T : Line} {m t : ℝ}

def center (h : ℝ) (p : Pt) : Pt := (p.2,p.1/h)
def height (g : Geometry) (h : ℝ) (f : Field) (p : Pt) := g.tubeField h f p

structure Peak (g : Geometry) (h : ℝ) (f : Field) (a : ℝ) (T : Line) (m : ℝ) (p : Pt) : Prop
    extends Top g h f a T m p where
  positive : 0 < |height g h f p|
  central : |h*p.2| < g.r₀/4

structure Step (g : Geometry) (h : ℝ) : Prop extends Tube g h where
  short : h ≤ g.r₀/4
  window : 2*√h ≤ g.r₀/2

lemma step (hg : g.Admissible) : ∀ᶠ h in 𝓝[>] (0:ℝ), Step g h := by
  have ht : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr := ht.const_mul 2
  rw [mul_zero] at hr
  filter_upwards [Wall.Jet.small_one,hr.eventually (ge_mem_nhds (half_pos hg.tubular.1)),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by linarith [hg.tubular.1] :
      0 < g.r₀/4))] with h hh hw hl using ⟨⟨hg,hh.1⟩,hl,hw⟩

lemma location (hh : 0 < h) (p : Pt) : point h (center h p) = p := by
  simp only [point,center,mul_div_cancel₀ _ hh.ne']

namespace Peak
variable (b : Step g h) (e : Peak g h f a T m p)
include b e

lemma disk (hz : rad2 (center h p) z ≤ 1) :
    z.1 ∈ core g h ∧ |h*z.2-p.1| ≤ h ∧ |p.2|-|z.1| ≤ 1 := by
  obtain ⟨hx,hy⟩ := coordinates hz
  change |z.1-p.2| ≤ 1 at hx
  change |z.2-p.1/h| ≤ 1 at hy
  have ht := mul_le_mul_of_nonneg_left hy b.pos.le
  rw [← abs_of_pos b.pos,← abs_mul,abs_of_pos b.pos,mul_sub,mul_div_cancel₀ _ b.pos.ne',
    mul_one] at ht
  refine ⟨?_,ht,?_⟩
  · change |h*z.1| ≤ g.r₀/2
    rw [abs_mul,abs_of_pos b.pos]
    have he := e.central
    rw [abs_mul,abs_of_pos b.pos] at he
    have hm := mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub z.1 p.2).trans hx) b.pos.le
    linarith only [he,hm,b.short]
  rw [abs_sub_comm] at hx
  exact (abs_sub_abs_le_abs_sub p.2 z.1).trans hx

lemma near (ha : 0 < a) (hL : 0 < L) (u : Scale T L)
    (hz : rad2 (center h p) z ≤ 1) :
    |g.tubeField h f (point h z)| ≤ |height g h f p| * exp (L+a) := by
  obtain ⟨hs,ht,hr⟩ := e.disk b hz
  apply (e.local_bound (z:=point h z) (t:=1) hs b.pos u hL (by simpa [point] using ht)).trans
  apply mul_le_mul_of_nonneg_left _ e.positive.le
  rw [mul_one]
  exact exp_le_exp.mpr (by dsimp [point]; linarith only [mul_le_mul_of_nonneg_left hr ha.le])

lemma window_bound (ha : 0 < a) (hL : 0 < L) (u : Scale T L) (ht : |y-p.1| ≤ h) :
    WindowBound g h f y (|height g h f p| * exp (L*2 + a*|p.2|)) := by
  intro t ht' s hs
  have hc : s ∈ core g h := (band_bound b.pos hs).trans b.window
  have hi : |t-p.1| ≤ h*2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp ht,ht'.1,ht'.2,b.pos]
  apply (e.local_bound (z:=(t,s)) hc b.pos u hL hi).trans
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _)) ha.le))) e.positive.le

end Peak

end Tangential.ModePeak
