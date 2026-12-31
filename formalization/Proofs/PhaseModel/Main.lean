module
public import Proofs.PhaseSolve.Inheritance

/-! The normalized leading profile as a parametrized family and as a graph vector. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

def primary : Data := fun p => profile b p.2.2
def frequency (c : Cells) (p : Point) := speed c p.2.2
def leading (p : Point) := disk b p.2.2

lemma wave_view (hy : ∀ t, Y (sweep p t) = turn b t (Y p)) :
    wave (view b Y) p = b.angles (Y p) := by
  funext z
  rw [PhaseOrbit.wave,view_angle,hy,translate,shift,zero_add]

lemma load_view (hs : Stable U) (hy : Cov b U Y) (hv : Family U (view b Y)) (hp : p ∈ U) :
    load c (view b Y) p = b.R (Y p) := by
  refine Lp.ext ((load_ae b hs hv hp).trans ?_)
  rw [wave_view b (hy.spin _ hp),b.B_angles]
  exact (b.R_ae _).symm

lemma load_cov (hs : Stable U) (hv : Family U v) : Cov b U (load c v) :=
  ⟨fun _ hp => load_smooth b hs hv hp,fun _ hp => load_turn b hs hv hp⟩

include hu h

lemma primary_family : Family U (primary b) :=
  PhaseJoint.compose (A:=fun p : Point => p.2.2) (disk_family b h) hu.opened
    (fun p hp => hu.small p hp) (by intros; fun_prop)

lemma leading_cov : Cov b U (leading b) :=
  ⟨fun _ hp => project (disk_analytic b h (hu.small _ hp)).contDiffAt,
    fun _ hp => equivariant b h (hu.small _ hp)⟩

lemma frequency_basic : Basic U (frequency c) :=
  ⟨fun _ hp => project (speed_smooth h (hu.small _ hp)),fun p _ t => by
    simp only [frequency,sweep,speed,spin_act]⟩

lemma primary_wave (hp : p ∈ U) : wave (primary b) p = b.angles (disk b p.2.2) :=
  wave_view b ((leading_cov b h hu).spin _ hp)

lemma primary_field (hp : p ∈ U) : (b.B (disk b p.2.2) : Field) =
    stretch c.kStar (wave (primary b) p) := by
  rw [primary_wave b h hu hp,b.B_angles]

lemma primary_load (hp : p ∈ U) : load c (primary b) p = b.R (disk b p.2.2) :=
  load_view b hu.stable (leading_cov b h hu) (primary_family b h hu) hp

lemma equation (hp : p ∈ U) (s : ℝ) :
    -dn (dn (primary b)) p s - (frequency c p)^2 * theta (theta (primary b)) p s +
      2*c.upper s*primary b p s = (primary b p s)^2 := by
  have he : DeficitPDE c.upper (orbit sweep (frequency c) (primary b) p) :=
    disk_eq b h (hu.small p hp)
  have ht := he.2 (s,0)
  rw [hu.stable.flow.lap (primary_family b h hu).param hp] at ht
  simp only [orbit,mul_zero,sweep_zero] at ht
  rw [neg_add] at ht
  rw [sub_eq_add_neg]
  exact ht

end Tangential.PhaseModel
