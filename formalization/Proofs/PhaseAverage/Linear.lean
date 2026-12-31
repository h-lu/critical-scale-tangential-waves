module
public import Proofs.PhaseLine.Uniform

/-! A compact average along a continuous family of linear changes of coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {u : E → ℝ} {F : ℝ → E → ℝ} {p v : E} {w : Line}
  {T t : ℝ} {n m : ℕ} {Q : ℝ → E →L[ℝ] E}

def avg (T : ℝ) (Q : ℝ → E →L[ℝ] E) (w : Line) (u : E → ℝ) (p : E) :=
  ∫ r in Ioo 0 T, w r * u (Q r p)

def gradient (Q : ℝ → E →L[ℝ] E) (w : Line) (u : E → ℝ) (z : E × ℝ) :=
  w z.2 • (fderiv ℝ u (Q z.2 z.1)).comp (Q z.2)

structure Motion (U : Set E) (T : ℝ) (Q : ℝ → E →L[ℝ] E) : Prop where
  opened : IsOpen U
  continuous : Continuous Q
  maps : ∀ r ∈ Icc 0 T, MapsTo (Q r) U U

variable (h : Motion U T Q) (hw : Continuous w) (hu : ContDiffOn ℝ ∞ u U)
include h hw hu

lemma gradient_cont :
    ContinuousOn (gradient Q w u) (U ×ˢ Icc 0 T) := by
  have hd := (hu.fderiv_of_isOpen h.opened (m:=∞) (by simp)).continuousOn
  have hl : Continuous (fun z : E × ℝ => Q z.2) := h.continuous.comp continuous_snd
  have ha : MapsTo (fun z : E × ℝ => Q z.2 z.1) (U ×ˢ Icc 0 T) U :=
    fun z hz => h.maps _ hz.2 hz.1
  exact (hw.comp continuous_snd).continuousOn.smul
    ((hd.comp (hl.clm_apply continuous_fst).continuousOn ha).clm_comp hl.continuousOn)

lemma derivative (hp : p ∈ U) :
    HasFDerivAt (avg T Q w u) (∫ r in Ioo 0 T, gradient Q w u (p,r)) p := by
  let f := fun p r => w r * u (Q r p)
  have hh (x : E) (hx : x ∈ U) (r : ℝ) (hr : r ∈ Icc 0 T) :
      HasFDerivAt (fun y => f y r) (gradient Q w u (x,r)) x := by
    have hd := (hu.contDiffAt (h.opened.mem_nhds (h.maps r hr hx))).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp x (Q r).hasFDerivAt).const_mul (w r)
  have hc : ContinuousOn (Function.uncurry f) (U ×ˢ Icc 0 T) := by
    exact (hw.comp continuous_snd).continuousOn.mul (hu.continuousOn.comp
      ((h.continuous.comp continuous_snd).clm_apply continuous_fst).continuousOn
      (fun z hz => h.maps _ hz.2 hz.1))
  have hj : ContinuousOn (fun z : E × ℝ => fderiv ℝ (fun y => f y z.2) z.1)
      (U ×ˢ Icc 0 T) := (gradient_cont h hw hu).congr fun z hz => (hh _ hz.1 _ hz.2).fderiv
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜:=ℝ) (μ:=volume)
    (F:=f) (h.opened.mem_nhds hp) isCompact_Icc measurableSet_Ioo measure_Ioo_lt_top.ne
    Ioo_subset_Icc_self hc (fun r hr x hx => (hh _ hx _ hr).differentiableAt.differentiableWithinAt) hj
  exact hd.congr_fderiv (setIntegral_congr_fun measurableSet_Ioo
    fun r hr => (hh _ hp r (Ioo_subset_Icc_self hr)).fderiv)

lemma direction (hp : p ∈ U) (v : E) : fderiv ℝ (avg T Q w u) p v =
    ∫ r in Ioo 0 T, w r * fderiv ℝ u (Q r p) (Q r v) := by
  have hc : ContinuousOn (fun r => gradient Q w u (p,r)) (Icc 0 T) :=
    (gradient_cont h hw hu).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr => ⟨hp,hr⟩)
  rw [(derivative h hw hu hp).fderiv,ContinuousLinearMap.integral_apply
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  rfl

end Tangential.PhaseAverage
