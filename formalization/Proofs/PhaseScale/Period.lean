module
public import Proofs.PhaseScale.Transfer

/-! Preservation of periodicity in the slow coordinate and the undeformed endpoint. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

variable (hs : Source b g v m) (hr : Solved b g v m w n)
include hs hr

lemma start_restore (hp : p ∈ band g c) (hz : p.1 = 0) :
    restore g w p = 0 ∧ speedUp g n p = 0 := by
  have hv : VanishAt (unitBand g c) (normalize g v) (divide g m) (base p) := by
    intro Z hZ
    obtain ⟨ha,hb⟩ := hs.start _ (up_mem hZ) hz
    constructor
    · funext s; rw [normalize,ha,Pi.zero_apply,mul_zero]; rfl
    rw [divide,hb,mul_zero]
  obtain ⟨hw,hn⟩ := hr.vanish _ hv (localZ g p) (down_mem hp)
  change w (down g p) = 0 at hw
  change n (down g p) = 0 at hn
  constructor
  · funext s; rw [restore,hw,Pi.zero_apply,mul_zero]; rfl
  rw [speedUp,hn,mul_zero]

include hg

omit hs hr in
lemma up_period (p : Point) : up g (translated g p) = translated g (up g p) := by
  simp only [up,translated,place,base,amp,PhasePath.slope,slope_period hg]

omit hs hr in
lemma length_period (p : Point) : length g (translated g p) = length g p := by
  simp only [length,translated,base,scale,PhasePath.slope,slope_period hg]

omit hr in
lemma equal_period (p : Point) :
    EqualAt (unitBand g c) (normalize g v) (divide g m) (base (translated g p)) (base p) := by
  intro Z _ _
  let q := place (base p) Z
  change normalize g v (translated g q) = normalize g v q ∧ divide g m (translated g q) = divide g m q
  constructor
  · funext s
    rw [normalize,normalize,length_period hg,up_period hg,hs.family.periodic]
  rw [divide,divide,length_period hg,up_period hg,hs.target.periodic]

lemma restore_period (hp : p ∈ band g c) :
    restore g w (translated g p) = restore g w p ∧ speedUp g n (translated g p) = speedUp g n p := by
  have ht : translated g p ∈ band g c := (translate_mem hg p c).mpr hp
  have hz : localZ g (translated g p) = localZ g p := by
    simp only [localZ,translated,amp,PhasePath.slope,slope_period hg]
  have he := hr.equal _ _ (equal_period b hg hs p) (localZ g p)
    (by rw [← hz]; exact down_mem ht) (down_mem hp)
  constructor
  · funext s; rw [restore,restore,length_period hg,down,down,hz,he.1]
  rw [speedUp,speedUp,length_period hg,down,down,hz,he.2]

end Tangential.PhaseScale
