module
public import Proofs.PhysicalFull
public import Proofs.Turns.Linear

/-! Gaussian section integrals as exact profile projections with the normal metric factor. -/
@[expose] public noncomputable section
namespace Tangential.TraceTurn
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection Turns

variable {g : Geometry} {c : Cells} {h a η y : ℝ} {ξ : Line}
  {R r u v f : Field} {w : Double} {i : ℕ}


def window (g : Geometry) (c : Cells) (ξ : Line) (h : ℝ) : Field :=
  fun p => ξ (√h*p.2)*exp (-3*(g.b c p.1)^2*p.2^2/5) * factor g h p

lemma profile (b : Setup g h R) (hξ : GaussianCutoff ξ) (c : Cells) :
    TubeLap.Profile g h (window g c ξ h) := by
  have hh := (ModeGaussian.regular b.geo c).smooth
  refine ⟨⟨fun s y => ?_,fun p hp => ?_⟩,?_⟩
  · simp only [window,Geometry.b,b.geo.k_period y,factor_period b.geo]
  · simp only [window,ModeGaussian.outside b.pos hξ hp,zero_mul]
  exact ((hξ.1.comp (by fun_prop)).mul (by fun_prop)).mul (factor_smooth b.geo h)

lemma raw (b : Setup g h R) (hξ : GaussianCutoff ξ) (c : Cells) (f : Field) :
    g.rGaussian c ξ h f = g.sectionPair h f (window g c ξ h) := by
  funext y
  rw [Geometry.rGaussian,ModeScale.full_line b (profile b hξ c)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ ReflectLift.band h
  · have he : factor g h (y,s) ≠ 0 :=
      (factor_pos b.geo (show (y,s) ∈ cover g h from ReflectLift.band_in b hs)).ne'
    rw [Reflection.inner,window,eq_div_iff he]
    ring
  simp only [Reflection.inner,window,ModeGaussian.outside b.pos hξ hs,zero_mul,mul_zero,zero_div]

lemma gaussian (b : Setup g h R) (hξ : GaussianCutoff ξ) (c : Cells) (f : Field) :
    g.G c ξ h f = g.projected h (window g c ξ h) f := raw b hξ c (g.tubeField h f)

lemma regular (b : Setup g h R) (hξ : GaussianCutoff ξ) (c : Cells)
    (hf : ContDiffOn ℝ ∞ f g.Ω) : ContDiff ℝ ∞ (g.G c ξ h f) := by
  rw [gaussian b hξ]
  exact TubeSource.projected_smooth b (profile b hξ c) hf

lemma amplitude (b : Setup g h R) (hξ : GaussianCutoff ξ) (c : Cells) :
    ContDiff ℝ ∞ (g.rGaussian c ξ h R) := by
  rw [raw b hξ]
  exact LevelPure.coeff b (profile b hξ c)

end Tangential.TraceTurn
