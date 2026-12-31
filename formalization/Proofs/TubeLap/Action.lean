module
public import Proofs.TubeLap.Profile

/-! Both lower-order coefficients of the separated test remain smooth periodic profiles. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

open ReflectLift Reflection

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

variable {r R V : Field}

lemma drift_period (hg : g.Admissible) (h y s : ℝ) :
    drift g h (y+g.ell,s) = drift g h (y,s) := by
  have hp : Function.Periodic (fun y => factor g h (y,s)) g.ell :=
    fun y => factor_period hg h y s
  exact congrArg₂ (· / ·) (hp.deriv y) (hp y)

lemma drift_smooth (hg : g.Admissible) (h : ℝ) :
    ContDiffOn ℝ ∞ (drift g h) (cover g h) :=
  (dx_smooth (factor_smooth hg h)).contDiffOn.div (factor_smooth hg h).contDiffOn
    fun _ hp => (factor_pos hg hp).ne'

lemma globalize (b : Setup g h R) (ht : Tab h g f)
    (hs : ContDiffOn ℝ ∞ f (cover g h)) : Profile g h f := by
  refine ⟨ht,contDiff_iff_contDiffAt.mpr fun p => ?_⟩
  by_cases hp : p.2 ∈ band h
  · exact hs.contDiffAt (cover_open.mem_nhds (band_in b hp))
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt
    (isClosed_Icc.isOpen_compl.mem_nhds hp)] with z hz using ht.zero z hz

namespace Profile
variable (hr : Profile g h r) (b : Setup g h R)
include hr b

lemma velocity : Profile g h (B g h r) := by
  refine globalize b ⟨?_,?_⟩ ?_
  · intro s y
    simp only [B,hr.x.periodic s y,hr.periodic s y,drift_period b.geo]
  · intro p hp
    simp only [B,hr.x.zero p hp,hr.zero p hp,mul_zero,add_zero]
  exact (contDiffOn_const.mul hr.x.smooth.contDiffOn).add
    ((contDiffOn_const.mul (drift_smooth b.geo h)).mul hr.smooth.contDiffOn)

lemma action (hv : ContDiffOn ℝ ∞ V g.Ω) : Profile g h (D g h V r) := by
  refine globalize b ⟨?_,?_⟩ ?_
  · intro s y
    simp only [D,hr.x.x.periodic s y,hr.x.periodic s y,hr.periodic s y,drift_period b.geo,
      hr.y'.periodic s y,hr.y'.y'.periodic s y,factor_period b.geo,
      b.geo.frame.curvature_period y,chart_period b.geo]
  · intro p hp
    simp only [D,hr.x.x.zero p hp,hr.x.zero p hp,hr.zero p hp,
      hr.y'.zero p hp,hr.y'.y'.zero p hp,mul_zero,add_zero,sub_zero]
  have ha := (factor_smooth b.geo h).contDiffOn (s:=cover g h)
  have hk : ContDiffOn ℝ ∞ (fun p : Pt => g.curvature p.1) (cover g h) :=
    ((SectionCut.curvature_reg b.geo).smooth.comp contDiff_fst).contDiffOn
  have hu : ContDiffOn ℝ ∞ (V ∘ chart g h) (cover g h) :=
    hv.comp (chart_smooth b.geo h).contDiffOn (fun _ hp => zone_subset b.geo (maps b.geo hp))
  exact ((((contDiffOn_const.mul hr.x.x.smooth.contDiffOn).add
    ((contDiffOn_const.mul (drift_smooth b.geo h)).mul hr.x.smooth.contDiffOn)).sub
    ((ha.pow 2).mul hr.y'.y'.smooth.contDiffOn)).sub
    (((ha.mul contDiffOn_const).mul hk).mul hr.y'.smooth.contDiffOn)).add
    (((ha.pow 2).mul hu).mul hr.smooth.contDiffOn)

end Profile

end Tangential.TubeLap
