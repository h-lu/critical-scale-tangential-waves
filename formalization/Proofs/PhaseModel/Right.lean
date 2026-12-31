module
public import Proofs.PhaseModel.Average

/-! The adjusted source has a rapidly decreasing periodic representative in the graph core. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

def rhs (v : Data) (n : Point → ℝ) : Data :=
  v - scalar (fun p => n p * (-2*frequency c p)) * theta (theta (primary b))

variable (hv : Family U v) (hn : Basic U n)
include h hu hv hn

lemma rhs_family : Family U (rhs b v n) := by
  have hf := frequency_basic h hu
  exact hv.sub ((angular_family (angular_family (primary_family b h hu))).scale
    (hn.mul ((constant _ (-2)).mul hf)).smooth)

lemma rhs_load (hp : p ∈ U) :
    D.embed (PhaseOrbit.core c (rhs b v n) p) = load c v p - n p • forcing b p.2.2 := by
  rw [forcing_load b h hu hp,smul_smul]
  change D.embed _ = D.embed (PhaseOrbit.core c v p) -
    _ • D.embed (PhaseOrbit.core c (theta (theta (primary b))) p)
  rw [← map_smul,← map_sub]
  apply congrArg D.embed
  apply Subtype.ext
  change (PhaseOrbit.core c (rhs b v n) p).val = (PhaseOrbit.core c v p).val -
    (n p * (-2 * frequency c p)) • (PhaseOrbit.core c (theta (theta (primary b))) p).val
  rw [core_read b hu.stable (rhs_family b h hu hv hn) hp,core_read b hu.stable hv hp,
    core_read b hu.stable (angular_family (angular_family (primary_family b h hu))) hp,
    ← map_smul,← map_sub]
  apply congrArg (stretch c.kStar)
  funext z
  simp only [PhaseOrbit.wave,rhs,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    scalar,hn.inv p hp,(frequency_basic h hu).inv p hp]

omit hn
variable (hw : Coupled b U (load c v) m W n)
include hw

lemma forced (hp : p ∈ U) :
    op b (frequency c p/c.kStar) (leading b p) (W p) =
      D.embed (PhaseOrbit.core c (rhs b v n) p) := by
  rw [rhs_load b h hu hv hw.basic hp]
  exact eq_sub_of_add_eq (hw.equation p hp)

lemma family : Family U (view b W) := by
  have hr := rhs_family b h hu hv hw.basic
  refine forced_family b (X:=leading b) (w:=PhaseOrbit.core c (rhs b v n)) hu.stable.flow
    (frequency_basic h hu).smooth (fun p hp => PhaseRadial.k_pos h (hu.small p hp))
    (fun p hp => ((leading_cov b h hu).smooth p hp).continuousAt) hw.cov.smooth
    (fun p hp => disk_core b h (hu.small p hp)) (primary_family b h hu)
    (lifted b hu.stable hr).local_input ?_ hw.cov.spin (fun _ hp => forced b h hu hv hw hp)
  exact hr.congr fun _ hp => funext fun s => (PhaseOrbit.trace b hu.stable hr hp s).symm

end Tangential.PhaseModel
