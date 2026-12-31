module
public import Proofs.PowerForm.Model

/-! The embedded scalar form, normal projection and moving-axis potential. -/
@[expose] public noncomputable section
namespace Tangential.PowerForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest PowerSpace
open scoped RealInnerProductSpace

variable {c : Cells} {W V f g R : Field} {ρ k a b : ℝ} {p q : Line}

lemma proj_pure (hr : Good R) (hn : ∀ z, proj R R z = 1) (hp : compactLine p) :
    proj R (pure hr hp) = p := by
  change proj R (transverse p * R) = p
  rw [Transverse.proj_cut,show proj R R = 1 from funext hn,mul_one]

lemma mass_right (u : D) (hr : Good R) (hp : compactLine p) :
    mass u (pure hr hp) = line (proj R u) p :=
  pair_cut (good u).on_strips hr hp

lemma mass_pure (hr : Good R) (hn : ∀ z, proj R R z = 1)
    (hp : compactLine p) (hq : compactLine q) :
    mass (pure hr hp) (pure hr hq) = line p q := by
  rw [mass_right,proj_pure hr hn]

lemma projection (hr : Good R) (hn : ∀ z, proj R R z = 1) (u : D) :
    ∃ v ∈ scalar R, Perp mass (scalar R) (u-v) := by
  have hp := (bounded u).projected (good u) hr
  refine ⟨pure hr hp,scalar_pure hr hp,?_⟩
  rintro w ⟨q,hq,hw⟩
  have he : w = pure hr hq := Subtype.ext hw
  rw [he,map_sub,LinearMap.sub_apply,mass_right,mass_pure hr hn,sub_self]

lemma orthogonal (hr : Good R) (hn : ∀ z, proj R R z = 1)
    {u : D} (hu : Perp mass (scalar R) u) : proj R u = 0 := by
  have hp := (bounded u).projected (good u) hr
  have he := hu _ (scalar_pure hr hp)
  rw [mass_right,← mass_pure hr hn hp hp] at he
  have hh := mass_metric.definite _ he
  rw [← proj_pure hr hn hp,hh]
  ext z
  simp [proj]

def coeff (V R : Field) := proj (MovingTest.op V R) R

lemma energy_pure (hv : Moderate (potential c W)) (hr : Good R)
    (hn : ∀ z, proj R R z = 1) (hp : compactLine p) (hq : compactLine q) :
    energy hv (pure hr hp) (pure hr hq) =
      line (p * coeff (potential c W) R - deriv (deriv p)) q := by
  rw [energy_symm,green]
  have he : MovingTest.pair (pure hr hq) (MovingTest.op (potential c W) (pure hr hp)) =
      MovingTest.pair (MovingTest.op (potential c W) (pure hr hp)) (pure hr hq) := by
    simp only [MovingTest.pair,mul_comm]
  rw [he]
  refine (pair_cut ((good (pure hr hp)).operator hv).on_strips hr hq).trans (congrArg
    (fun a => line a q) ?_)
  ext z
  rw [proj_op_move hr (good (pure hr hp)) hv,proj_pure hr hn hp]
  change proj _ (transverse p * R) z + 2 * deriv (proj _ (transverse p * R)) z - _ = _
  rw [Transverse.proj_cut,Transverse.proj_cut,show proj (dy R) R = 0 from
    funext (proj_normal hr hn),mul_zero,deriv_zero,Pi.zero_apply,mul_zero,add_zero]
  rfl

end Tangential.PowerForm
