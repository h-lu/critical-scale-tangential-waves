module
public import Proofs.ModeBounds.Pairing

/-! First derivatives of the two projected moments are bounded by the amplitude on a fast window. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

variable {L M N : ℝ} {w : Deformation.Double}

lemma mean_bound {x z : ℝ} (hη : η ∈ Icc (0:ℝ) 1) (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |Deformation.mean η x z| ≤ M := by
  have hp : 0 ≤ (1+η)/2 := by linarith only [hη.1]
  have hq : 0 ≤ (1-η)/2 := by linarith only [hη.2]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hp)
    (mul_le_mul_of_nonneg_left hz hq)).trans_eq (by ring)

def WindowBound (g : Geometry) (h : ℝ) (f : Field) (y M : ℝ) :=
  ∀ z ∈ Icc y (y+h), ∀ s ∈ band h, |g.tubeField h f (z,s)| ≤ M

lemma slope_bound (m : ClassicalMode g h R V η w f) (hη : η ∈ Icc (0:ℝ) 1)
    (u : Readout g a C L) (hR : Estimate a C R)
    (hr : TubeLap.Profile g h r) (ht : Block g h V a C r)
    (hs : Block g h V a C (mirror g h R r))
    (hM : 0 < M) (hf : WindowBound g h f y M) :
    |h * deriv (g.projected h r f) y| ≤ 5 * (L*M) := by
  have b := m.setup
  have hm := moving b hr
  have h₁ := hr.velocity b
  have h₂ := hm.velocity b
  have h₃ := hr.action b m.potential
  have h₄ := hm.action b m.potential
  have hc := m.smooth.mono (show g.Ω ⊆ g.closed from subset_closure)
  have hx := projected_smooth b hr hc
  have hs₁ := projected_smooth b h₁ hc
  have hs₂ := projected_smooth b (moving b h₂) hc
  have hy : ContDiff ℝ ∞ (mix η (g.projected h (TubeLap.B g h r) f)
      (backward g h R f (TubeLap.B g h (mirror g h R r)))) :=
    (contDiff_const.mul hs₁).add (contDiff_const.mul hs₂)
  apply ModeMoment.slope b.pos hx hy (m.identity r hr)
  intro z hz
  have hp {φ : Field} (hφ : TubeLap.Profile g h φ) (he : Estimate a C φ) :=
    u b hR hφ he hM (hf z hz)
  exact ⟨(hp hr ht.base).1,mean_bound hη (hp h₁ ht.velocity).1 (hp h₂ hs.velocity).2,
    mean_bound hη (hp h₃ ht.action).1 (hp h₄ hs.action).2⟩

lemma both (m : ClassicalMode g h R V η w f) (hη : η ∈ Icc (0:ℝ) 1)
    (u : Readout g a C L) (e : Bundle g h R V a C)
    (hM : 0 < M) (hf : WindowBound g h f y M) :
    |h * deriv (g.projected h R f) y| ≤ 5 * (L*M) ∧
    |h * deriv (backward g h R f (TubeLap.B g h R)) y| ≤ 5 * (L*M) := by
  have hr := TubeLap.base m.setup
  constructor
  · exact slope_bound m hη u e.section_est.base hr e.section_est
      (by rw [ModeMoment.fixed m.setup]; exact e.section_est) hM hf
  rw [ModeMoment.backward_velocity m.setup,deriv.neg,mul_neg,abs_neg]
  exact slope_bound m hη u e.section_est.base (hr.velocity m.setup) e.speed_est
    (by rw [ModeMoment.flipped m.setup]; exact e.speed_est.neg) hM hf

end Tangential.ModeBounds
