module
public import Proofs.PhaseShift.Crossing

/-! Exact upper equation in the moving normal coordinates on the fixed physical trace. -/
@[expose] public noncomputable section
namespace Tangential.PhaseShift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseUpper Wall.Expansion TubeMeasure

variable {g : Geometry} {c : Cells} {F A T : ℝ → Field} {P : Line}
  {I t y s δ a C : ℝ} {u v : Field} {f : Line} {x : Pt}

def left (g : Geometry) (T : ℝ → Field) (x : Pt) (t : ℝ) :=
  -dy (dy (T t)) x + T t x ^ 2 - (g.q (chart g t x) / t) ^ 2
def right (g : Geometry) (T : ℝ → Field) (x : Pt) (t : ℝ) :=
  g.curvature x.1 * dy (T t) x / factor g t x + lap g.p (chart g t x) +
    t * (dx (dx (T t)) x - TubeLap.drift g t x * dx (T t) x) / factor g t x ^ 2

lemma localized (b : Wall.Jet.Chart g) (hs : g.Solution t (A t))
    (hr : ContDiffOn ℝ ∞ (A t) g.closed) (hx : chart g t x ∈ b.O) :
    ∃ w : Field, ContDiff ℝ ∞ w ∧ w =ᶠ[𝓝 (chart g t x)] g.Bh A t ∧
      t^2 * lap w (chart g t x) = g.Bh A t (chart g t x) ^ 2 -
      (g.q (chart g t x)/t)^2 - t*lap g.p (chart g t x) := by
  let z := chart g t x
  have hz := b.geo.isOpen.mem_nhds (b.inside hx)
  have hd := (b.mul_smooth (hr.sub b.geo.smooth_p)).smooth
  have hn := hs.1
  refine ⟨t⁻¹ • (b.φ * (A t - g.p)),hd.const_smul t⁻¹,?_,?_⟩
  · filter_upwards [b.identity (A t - g.p) hx] with y hy
    rw [Pi.smul_apply,smul_eq_mul,hy,Pi.sub_apply,Geometry.Bh,div_eq_inv_mul]
  have he := lap_sub (hs.2.1.2.contDiffAt hz)
    ((Wall.classical_of_smooth b.geo.smooth_p).2.contDiffAt hz)
  rw [lap_smul,Pi.smul_apply,smul_eq_mul,Wall.local_lap (b.identity _ hx),he,Geometry.Bh]
  field_simp
  linarith only [hs.2.2.2 _ (b.inside hx)]

lemma equation (hg : g.Admissible) (hu : g.Upper c A) (h : Trace g c A T δ) (x : Pt) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), left g T x t = t * right g T x t := by
  obtain ⟨b⟩ := Wall.Jet.chart_exists hg
  obtain ⟨a,C,ha,hC,hb⟩ := hu.1
  have ht : Tendsto (fun t : ℝ => t * |x.2|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const |x.2|
  filter_upwards [Wall.small_iff.mp hb,h.near.loc,ht.eventually (gt_mem_nhds h.radius),
    ht.eventually (gt_mem_nhds hg.tubular.1),
    (chart_limit g x).eventually (b.opened.mem_nhds (b.at_curve x.1))]
    with t hs he h₁ h₂ hx
  have hp := hs.1.1
  have hc : x ∈ cover g t := by
    change |t*x.2| < _
    rwa [abs_mul,abs_of_pos hp]
  obtain ⟨w,hw,hh,hl⟩ := localized b hs.1 hs.2.1 hx
  have hf : T t =ᶠ[𝓝 x] g.tubeField t w :=
    (he _ h₁).trans (hh.symm.comp_tendsto ((chart_smooth hg t).continuous.tendsto x))
  have hd := (TubeLap.germ hf g t 0).trans (TubeLap.formula hg hc hw 0)
  have hh' : T t x = g.Bh A t (chart g t x) := (he _ h₁).eq_of_nhds
  simp only [TubeLap.D,TubeLap.op,Pi.zero_apply,mul_zero,zero_mul,add_zero,neg_mul,hl,← hh'] at hd
  have hn := (factor_pos hg hc).ne'
  rw [left,right]
  generalize g.q (chart g t x) / t = q at hd ⊢
  field_simp
  linarith only [hd]

end Tangential.PhaseShift
