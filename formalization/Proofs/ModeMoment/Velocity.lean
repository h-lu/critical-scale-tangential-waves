module
public import Proofs.ModeDecay.Exterior

/-! The covariant velocity is exactly orthogonal to the unit section. -/
@[expose] public noncomputable section
namespace Tangential.ModeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall TubeSource TubeWeak ReflectLift
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C D B M k r δ η : ℝ} {f V u R : Field} {w : Deformation.Double}
  {A : ℝ → Field} {cell : Cells}

variable {r₁ r₂ : Field} {y t : ℝ}

variable (b : Setup g h R)
include b

lemma velocity_point {p : Pt} (hp : p ∈ cover g h) :
    Reflection.inner g h (TubeLap.B g h R) R p =
      -h * (fderiv ℝ (Reflection.inner g h R R) p) (1,0) := by
  have hr := TubeLap.base b
  have ha := factor_smooth b.geo h
  have hs : ContDiffOn ℝ ∞ (Reflection.inner g h R R) (cover g h) :=
    (hr.smooth.mul hr.smooth).contDiffOn.div ha.contDiffOn (fun _ he => (factor_pos b.geo he).ne')
  have hd := slice_x hr.diff p
  have he := (hd.mul hd).div (slice_x (ha.differentiable (by simp)) p) (factor_pos b.geo hp).ne'
  rw [← dx_eq ((hs.contDiffAt (cover_open.mem_nhds hp)).differentiableAt (by simp))]
  unfold dx
  erw [he.deriv]
  have h₀ := (factor_pos b.geo hp).ne'
  rw [Reflection.inner,TubeLap.B,TubeLap.drift]
  simp only [Pi.mul_apply,Prod.mk.eta]
  field_simp
  ring

lemma orthogonal (y : ℝ) : g.sectionPair h (TubeLap.B g h R) R y = 0 := by
  have hr := TubeLap.base b
  have ha := factor_smooth b.geo h
  have hs : ContDiffOn ℝ ∞ (Reflection.inner g h R R) (cover g h) :=
    (hr.smooth.mul hr.smooth).contDiffOn.div ha.contDiffOn (fun _ he => (factor_pos b.geo he).ne')
  have hu : -(2/√h) ≤ 2/√h := neg_le_self (by positivity)
  have hb : {y} ×ˢ uIcc (-(2/√h)) (2/√h) ⊆ cover g h := by
    rw [uIcc_of_le hu]
    exact fun _ hp => band_in b hp.2
  have ht := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn cover_open
    (hs.of_le (m:=1) (by simp)) hb).2
  have hc : (fun z => ∫ s in -(2/√h)..(2/√h), Reflection.inner g h R R (z,s)) =
      fun _ => (1:ℝ) := by
    funext z
    rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
    exact (truncate b hr R z).symm.trans (b.input.2.2.2.2 z)
  rw [hc] at ht
  have he := ht.unique (hasDerivAt_const y (1:ℝ))
  rw [truncate b hr,band,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu]
  refine (intervalIntegral.integral_congr (g:=fun s => -h *
    (fderiv ℝ (Reflection.inner g h R R) (y,s)) (1,0))
      (fun s hs => velocity_point b (hb (show (y,s) ∈ _ from ⟨rfl,hs⟩)))).trans ?_
  rw [intervalIntegral.integral_const_mul,he,mul_zero]

lemma fixed : mirror g h R R = R := by
  funext p
  rw [mirror_eq,b.input.2.2.2.2 p.1]
  ring

lemma flipped : mirror g h R (TubeLap.B g h R) = -TubeLap.B g h R := by
  funext p
  rw [mirror_eq,orthogonal b,Pi.neg_apply]
  ring

lemma backward_velocity (f : Field) :
    backward g h R f (TubeLap.B g h R) = -g.projected h (TubeLap.B g h R) f := by
  funext y
  rw [backward,flipped b,Pi.neg_apply,projected,projected,fiber_eq,fiber_eq,← integral_neg]
  simp only [Reflection.inner,Pi.neg_apply,mul_neg,neg_div]

end Tangential.ModeMoment
