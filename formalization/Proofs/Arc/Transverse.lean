module
public import Proofs.Arc.Nearest

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry}

def normalSlope (g : Geometry) (p : Pt) :=
  fderiv ℝ g.q (g.tube p.1 p.2) (g.normal p.1)

lemma normal_slope {y r : ℝ} (b : Frame g) (hm : g.tube y r ∈ g.Ω) :
    HasDerivAt (fun s => g.q (g.tube y s)) (normalSlope g (y,r)) r := by
  have hs : HasDerivAt (g.tube y) (g.normal y) r := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' r).smul_const (g.normal y)).const_add (g.γ y)
  exact ((b.q_at hm).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hs

namespace Frame
variable (b : Frame g)
include b

lemma curvature_cont : Continuous g.curvature := by
  have hu := (contDiff_infty_iff_deriv.mp b.smooth).2.continuous
  have hv := (contDiff_infty_iff_deriv.mp b.normal_smooth).2.continuous
  exact (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)

lemma curvature_period : Function.Periodic g.curvature g.ell := by
  intro t
  simp only [Geometry.curvature,b.periodic.deriv t,b.n_period.deriv t]

lemma reduce_both (y : ℝ) :
    ∃ z ∈ Icc 0 g.ell, g.γ z = g.γ y ∧ g.curvature z = g.curvature y := by
  obtain ⟨z,hz,he⟩ := b.reduce y
  obtain ⟨m,hm⟩ := (b.simple _ _).mp he
  have h := b.curvature_period.int_mul m y
  rw [show y + m*g.ell = z by linarith only [hm]] at h
  exact ⟨z,hz,he,h⟩

lemma slope_cont (t : ℝ) : ContinuousAt (normalSlope g) (t,0) := by
  have hl : g.tube t 0 ∈ g.Ω := by rw [tube_zero];exact b.mem _
  have hg := ((b.q_at hl).fderiv_right (m:=∞) (by simp)).continuousAt
  have hw := hg.comp (f:=fun p : Pt => g.tube p.1 p.2) (b.tube_smooth.continuous.continuousAt (x:=(t,0)))
  exact hw.clm_apply (b.normal_smooth.continuous.comp continuous_fst).continuousAt

lemma transverse :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ t r, |r| < R →
      g.tube t r ∈ g.Ω ∧ a < normalSlope g (t,r) ∧ 0 < 1 + g.curvature t*r := by
  have hk : Continuous g.κ := by
    apply continuous_mag.comp
    exact continuous_iff_continuousAt.mpr fun t =>
      (grad_smooth_at (b.q_at (b.mem t))).continuousAt.comp b.smooth.continuous.continuousAt
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr b.length.le)
    hk.continuousOn
  let a := g.κ t/2
  have ha : 0 < a := half_pos (b.pos t)
  let P := fun t r => g.tube t r ∈ g.Ω ∧ a < normalSlope g (t,r) ∧ 0 < 1 + g.curvature t*r
  have he (y) (hy : y ∈ Icc 0 g.ell) : ∀ᶠ z : Pt in 𝓝 (y,0), P z.1 z.2 := by
    have h₁ := b.tube_smooth.continuous.continuousAt (x:=(y,0))
    have h₂ : a < normalSlope g (y,0) := by
      change a < fderiv ℝ g.q (g.tube y 0) (g.normal y)
      rw [tube_zero,b.normal_deriv]
      exact (half_lt_self (b.pos t)).trans_le (ht hy)
    have h₃ : Continuous (fun p : Pt => 1 + g.curvature p.1*p.2) :=
      continuous_const.add ((b.curvature_cont.comp continuous_fst).mul continuous_snd)
    have hl : g.tube y 0 ∈ g.Ω := by rw [tube_zero];exact b.mem y
    have h4 : 0 < 1 + g.curvature y*0 := by simp
    filter_upwards [h₁ (b.opened.mem_nhds hl),(b.slope_cont y) (lt_mem_nhds h₂),
      h₃.continuousAt (x:=(y,0)) (lt_mem_nhds h4)] with z h₁' h₂' h₃'
    exact ⟨h₁',h₂',h₃'⟩
  obtain ⟨R,hR,hr⟩ := strip isCompact_Icc P he
  refine ⟨a,R,ha,hR,fun y r h => ?_⟩
  obtain ⟨z,hz,hy,hk⟩ := b.reduce_both y
  have hb := hr z hz r (by rwa [Real.norm_eq_abs])
  simpa only [P,normalSlope,Geometry.tube,Geometry.normal,Geometry.κ,hy,hk] using hb

end Frame

end Tangential.Arc
