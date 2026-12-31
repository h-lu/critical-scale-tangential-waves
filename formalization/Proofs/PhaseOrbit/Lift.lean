module
public import Proofs.PhaseOrbit.Base

/-! Periodic lifts to the angular and the critical cylinder, with equivariant mass coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

def lift (k : ℝ) (u : Data) (x : Point × ℝ) := u (sweep x.1 (k*x.2))
def wave (u : Data) (p : Point) : Field := fun z => u (sweep p z.2) z.1

lemma bundle (hs : Stable U) (hu : Family U u) {k T : ℝ} (ht : 0 < T)
    (he : k*T = tau) : PhaseMass.Bundle U T (lift k u) := by
  refine ⟨ht,PhaseJoint.compose (A:=fun x : Point × ℝ => sweep x.1 (k*x.2))
    hu (hu.opened.prod isOpen_univ) (fun x hx => hs _ hx.1 _) ?_,?_⟩
  · intro x _
    unfold sweep spin
    fun_prop
  intro p _ t
  rw [lift,lift,mul_add,he,sweep_period]

lemma wave_core (hs : Stable U) (hu : Family U u) (hp : p ∈ U) : Core tau (wave u p) := by
  have he : PhaseMass.field (lift 1 u) p = wave u p := by
    funext z; simp only [PhaseMass.field,lift,wave,one_mul]
  rw [← he]
  exact (bundle hs hu (show 0 < tau by unfold tau; positivity) (one_mul _)).core hp

lemma wave_y (hs : Stable U) (hu : Family U u) (hp : p ∈ U) :
    dy (wave u p) = wave (theta u) p := by
  funext z
  exact (circle hs hu hp z.1 z.2).deriv

lemma wave_x (u : Data) (p : Point) : dx (wave u p) = wave (dn u) p := rfl

def core (c : Cells) (u : Data) := PhaseMass.input c.LStar (lift c.kStar u)
def load (c : Cells) (u : Data) := PhaseMass.mass c.LStar (lift c.kStar u)

variable (b : Frame c c.LStar) (hs : Stable U) (hu : Family U u)
include b hs hu

lemma lifted : PhaseMass.Bundle U c.LStar (lift c.kStar u) :=
  bundle hs hu b.pos b.lines.critical_period

lemma load_smooth (hp : p ∈ U) : ContDiffAt ℝ ∞ (load c u) p :=
  (lifted b hs hu).smooth_mass.contDiffAt (hu.opened.mem_nhds hp)

lemma core_read (hp : p ∈ U) :
    (core c u p).val = stretch c.kStar (wave u p) := (lifted b hs hu).val hp

lemma trace (hp : p ∈ U) (s : ℝ) : (core c u p).val (s,0) = u p s := by
  rw [core_read b hs hu hp,stretch_apply,wave,mul_zero,sweep_zero]

lemma load_ae (hp : p ∈ U) :
    (load c u p : Field) =ᵐ[volume.restrict (region (some c.LStar))]
      stretch c.kStar (wave u p) := (lifted b hs hu).ae hp

lemma load_turn (hp : p ∈ U) (α : ℝ) :
    load c u (sweep p α) = turn b α (load c u p) := by
  change D.embed (core c u _) = b.act _ (D.embed (core c u _))
  rw [b.act_embed]
  apply congrArg D.embed
  apply Subtype.ext
  change (core c u _).val = shift (core c u p).val _
  rw [core_read b hs hu (hs p hp α),core_read b hs hu hp]
  funext z
  simp only [stretch_apply,wave,shift,mul_add,mul_inv_cancel_left₀ b.lines.kStar_pos.ne',
    sweep_add]

end Tangential.PhaseOrbit
