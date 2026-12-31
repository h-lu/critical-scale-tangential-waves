module
public import Proofs.CapDrift.System

/-! The derivative of the velocity field contributes only a column combination, killed by both constraints. -/
@[expose] public noncomputable section
namespace Tangential.CapDrift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseLine PhaseFlux PhaseInterior PhaseSection PhaseBracket CapSpace CapEmbed CapProject

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : Point} {α β j k B C e R L ε I₁ : ℝ} {u v : Field} {F : ℝ → Field}
    {X Y w z : Pt} {U V W : Space} {D η : ℝ} {f : Field} {E J H T S : Pair} {N M L₀ G : Line}

open PhaseDecay hiding wave

lemma skew_left (U V W : Space) : skew (U+V) W = skew U W + skew V W := by
  rw [swap,skew_add,neg_add,← swap,← swap]

lemma skew_plane (hh : d.Valid h) (hp : p ∈ zone I₀) (hx : q.1 = 0) (hy : q.2.1 = 0)
    (hz : CapProject.pair d h p U = 0) : skew (col d h q p) U = 0 := by
  obtain ⟨ha,hb⟩ := test_zero.mp hz
  rw [← sheet_d hh hp,plane q hx hy,map_add,map_smul,map_smul,sheet_d hh hp,sheet_d hh hp,
    swap,skew_add,skew_scale,skew_scale,swap U,swap U,ha,hb]
  ring

lemma commuted {U : Data} (hh : d.Valid h) (hp : p ∈ zone I₀)
    (hu : Family (PhaseSection.interior g c) U) (q : Point) :
    pack (step q (vary (direction d h) U) p) =
      pack (step (direction d h p) (step q U) p) +
      pack (step (fderiv ℝ (direction d h) p q) U p) := by
  have ht := zone_patch d hp
  have hv := (regular_speed d hh p ht).differentiableAt (by simp)
  rw [← CapSpace.add (PhaseLine.square (((hu.next q).next (direction d h p))).param ht)
    (PhaseLine.square (hu.next _).param ht)]
  exact congrArg pack (funext (PhaseBracket.commute hu ht hv q))

lemma tangent_space (hh : d.Valid h) (hp : p ∈ zone I₀) (q : Point) :
    toSpace (tangent d h p q) = fderiv ℝ (col d h q) p (direction d h p) +
      col d h (fderiv ℝ (direction d h) p q) p := by
  rw [col_d hh hp]
  exact Prod.ext (commuted (U:=pos d h) hh hp (profile d hh) q)
    (commuted (U:=mom d h) hh hp (momentum d hh) q)

lemma column_change (hh : d.Valid h) (hp : p ∈ zone I₀) (q : Point)
    (hz : CapProject.pair d h p U = 0) :
    skew (toSpace (tangent d h p q)) U = skew (fderiv ℝ (col d h q) p (direction d h p)) U := by
  have hv : TraceFree (direction d h) p := free (invariant d hh) (zone_patch d hp) h
  rw [tangent_space hh hp,skew_left,skew_plane hh hp (hv.first q) (hv.second q) hz,add_zero]

def scalar (d : Built g c A I₀) (h : ℝ) (p : Point) (U V : Space) (q : Point) :=
  skew (fderiv ℝ (col d h q) p (direction d h p)) (U-sheet d h p) +
    skew (col d h q p) (V-col d h (direction d h p) p)

lemma scalar_eq (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed) (hg : Good d h)
    (hz : action Z ≤ I₀) (hx : q.1 = 0) (hy : q.2.1 = 0)
    (hc : constraint d h (base h t Z) (CapProject.read d h f t) = 0) :
    scalar d h (base h t Z) (CapProject.read d h f t) (toSpace (physicalD d h f t)) q =
      ∫ s, source d h f t Z q s := by
  have hp : base h t Z ∈ zone I₀ := in_zone (h*t) hz
  have ha := wronskian (column_side hh hp hx hy) (gap_side hh hf hz t)
    (column_sq hh hp q) (gap_sq hh hf hz t) (tangent_sq hh hp q) (gapD_sq hh hf hz t)
    (source_eq hh hf hg hz hx hy t)
  rw [gap_space hh hf hz,gapD_space hh hf hz,column_change hh hp q hc] at ha
  exact ha

end Tangential.CapDrift
