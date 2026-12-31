module
public import Proofs.PhaseModel.Read

/-! Normalized linear correction with inheritance of equal and vanishing parameter slices. -/
@[expose] public noncomputable section
namespace Tangential.PhaseModel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial PhaseSolve
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ} {u v w : Data}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hu : DiskDomain c U)

variable {x y : Pt}

def EqualAt (U : Set Point) (v : Data) (m : Point → ℝ) (x y : Pt) :=
  ∀ Z, place x Z ∈ U → place y Z ∈ U →
    v (place x Z) = v (place y Z) ∧ m (place x Z) = m (place y Z)

def VanishAt (U : Set Point) (v : Data) (m : Point → ℝ) (x : Pt) :=
  ∀ Z, place x Z ∈ U → v (place x Z) = 0 ∧ m (place x Z) = 0

structure Result (U : Set Point) (v : Data) (m : Point → ℝ)
    (w : Data) (n : Point → ℝ) : Prop where
  family : Family U w
  basic : Basic U n
  equation : ∀ p ∈ U, ∀ s, linear (frequency c p) (n p) (stretchLine c.upper)
    (primary b) w p s = v p s
  flux : ∀ p ∈ U, variation (frequency c p) (n p) (primary b) w p = m p
  phase : ∀ p ∈ U, ∀ j, p.2.2 = polar j 0 → 0 ≤ j → gauge c w p
  equal : ∀ x y, EqualAt U v m x y → EqualAt U w n x y
  vanish : ∀ x, VanishAt U v m x → VanishAt U w n x

variable (hv : Family U v)
include b hu hv

lemma equal_load (he : EqualAt U v m x y) (hp : place x Z ∈ U) (hq : place y Z ∈ U) :
    load c v (place x Z) = load c v (place y Z) := by
  change D.embed (PhaseOrbit.core c v (place x Z)) = D.embed (PhaseOrbit.core c v (place y Z))
  apply congrArg D.embed
  apply Subtype.ext
  rw [core_read b hu.stable hv hp,core_read b hu.stable hv hq]
  apply congrArg (stretch c.kStar)
  funext z
  exact (congrFun (he _ (hu.stable _ hp z.2) (hu.stable _ hq z.2)).1 z.1)

lemma zero_load (he : VanishAt U v m x) (hp : place x Z ∈ U) :
    load c v (place x Z) = 0 := by
  change D.embed (PhaseOrbit.core c _ _) = 0
  rw [← map_zero D.embed]
  apply congrArg D.embed
  apply Subtype.ext
  rw [core_read b hu.stable hv hp]
  funext z
  exact congrFun (he _ (hu.stable _ hp (c.kStar*z.2))).1 z.1

include h in
theorem correction (hm : Target U m)
    (he : ∀ p ∈ U, 0 < action p.2.2 → mean v (theta (primary b)) p = 0) :
    ∃ w n, Result b U v m w n := by
  obtain ⟨W,n,hw⟩ := PhaseSolve.solve b h hu (sources b h hu hv hm he)
  refine ⟨_,_,family b h hu hv hw,hw.basic,fun _ hp => read_equation b h hu hv hw hp,
    fun _ hp => read_flux b h hu hv hw hp,fun _ hp _ => read_gauge b hw hp,?_,?_⟩
  · intro x y he Z hp hq
    obtain ⟨hn,hw'⟩ := hw.agree hw hu.opened hu.opened hp hq (fun _ hp hq =>
      ⟨equal_load b hu hv he hp hq,(he _ hp hq).2⟩)
    exact ⟨funext fun s => by rw [view_angle,view_angle,hw'],hn⟩
  intro x he Z hp
  obtain ⟨hn,hw'⟩ := hw.vanish hu.opened hp (fun _ hp =>
    ⟨zero_load b hu hv he hp,(he _ hp).2⟩)
  exact ⟨funext fun s => by rw [view_angle,hw',map_zero]; rfl,hn⟩

end Tangential.PhaseModel
