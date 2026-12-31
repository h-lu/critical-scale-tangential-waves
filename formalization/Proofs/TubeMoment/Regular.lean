module
public import Proofs.TubeMoment.Cover

/-! All normal moments gain derivatives simultaneously by testing the paired equation. -/
@[expose] public noncomputable section
namespace Tangential.TubeMoment
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak PeriodicWeak MovingTest

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

def moment (g : Geometry) (h : ℝ) (f r : Field) : Line :=
  continuousRep (g.projected h r f)

def average (g : Geometry) (h : ℝ) (η : ℝ) (R f r s : Field) :=
  TubeWeak.mix η (moment g h f r) (moment g h f (mirror g h R s))

lemma average_c {k : ℕ∞ω} {s : Field} (hr : ContDiff ℝ k (moment g h f r))
    (hs : ContDiff ℝ k (moment g h f (mirror g h R s))) (η : ℝ) :
    ContDiff ℝ k (average g h η R f r s) :=
  (contDiff_const.mul hr).add (contDiff_const.mul hs)

variable (b : TubeWeak.State g h R V η w)
include b

lemma equation (hr : TubeLap.Profile g h r) :
    Relation h (g.projected h r w.1.1) (velocity g h R η w r) (load g h R V η w r) := by
  have hm := moving b.setup hr
  have h₁ := proj_data b.setup b.domain.1.2.1 hr
  have h₂ := (proj_data b.setup b.domain.1.2.1 (hr.velocity b.setup)).mix
    (proj_data b.setup b.domain.2.1.2.1 (hm.velocity b.setup)) η
  have h₃ := (proj_data b.setup b.domain.1.2.1 (hr.action b.setup b.potential)).mix
    (proj_data b.setup b.domain.2.1.2.1 (hm.action b.setup b.potential)) η
  have ht := b.setup.geo.length
  exact ⟨b.setup.pos,h₁.loc ht,h₂.loc ht,h₃.loc ht,to_cover ht h₁ h₂ h₃ (b.moments hr)⟩

lemma continuous (hr : TubeLap.Profile g h r) :
    g.projected h r w.1.1 =ᵐ[volume] moment g h w.1.1 r ∧ Continuous (moment g h w.1.1 r) :=
  (equation b hr).continuous

lemma period (hr : TubeLap.Profile g h r) :
    Function.Periodic (moment g h w.1.1 r) g.ell :=
  periodic_rep (TubeWeak.periodic b.setup hr _) (continuous b hr).1 (continuous b hr).2

lemma combine {s : Field} (hr : TubeLap.Profile g h r) (hs : TubeLap.Profile g h s) :
    TubeWeak.mix η (g.projected h r w.1.1) (g.projected h s w.2.1) =ᵐ[volume]
      average g h η R w.1.1 r s := by
  have he := (back b.setup b.domain hs).trans (continuous b (moving b.setup hs)).1
  filter_upwards [(continuous b hr).1,he] with y hy hk
  exact congrArg₂ (mean η) hy hk

lemma order (n : ℕ) (hr : TubeLap.Profile g h r) :
    ContDiff ℝ n (moment g h w.1.1 r) := by
  induction n generalizing r with
  | zero => rw [Nat.cast_zero,contDiff_zero]; exact (continuous b hr).2
  | succ n ih =>
    have hm := moving b.setup hr
    have h₁ := hr.velocity b.setup
    have h₂ := hm.velocity b.setup
    have h₃ := hr.action b.setup b.potential
    have h₄ := hm.action b.setup b.potential
    exact (equation b hr).improve (combine b h₁ h₂)
      (average_c (ih h₁) (ih (moving b.setup h₂)) η) (combine b h₃ h₄)
      (average_c (ih h₃) (ih (moving b.setup h₄)) η)

theorem smooth (hr : TubeLap.Profile g h r) : ContDiff ℝ ∞ (moment g h w.1.1 r) :=
  contDiff_infty.mpr fun n => order b n hr

lemma second (hr : TubeLap.Profile g h r) :
    g.projected h r w.2.1 =ᵐ[volume] moment g h w.1.1 (mirror g h R r) :=
  (back b.setup b.domain hr).trans (continuous b (moving b.setup hr)).1

end Tangential.TubeMoment
