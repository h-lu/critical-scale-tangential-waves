module
public import Proofs.PhaseScale.Start

/-! Transfer of source conditions to the normalized disk and of the linear identities back to the band. -/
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

structure Freq (g : Geometry) (c : Cells) (m : Point → ℝ) : Prop extends Basic (band g c) m where
  periodic : ∀ p, m (translated g p) = m p

structure Source (g : Geometry) (v : Data) (m : Point → ℝ) : Prop where
  family : Regular g c v
  target : Freq g c m
  axis : ∀ p ∈ band g c, PhaseScalar.level p = 0 → m p = 0
  orthogonal : ∀ p ∈ band g c, mean v (theta (initial b g)) p = 0
  start : ∀ p ∈ band g c, p.1 = 0 → v p = 0 ∧ m p = 0

structure Correction (g : Geometry) (v : Data) (m : Point → ℝ)
    (w : Data) (n : Point → ℝ) : Prop where
  family : Regular g c w
  freq : Freq g c n
  equation : ∀ p ∈ band g c, ∀ s, linear (rate g c p) (n p) (upper g c)
    (initial b g) w p s = v p s
  flux : ∀ p ∈ band g c, variation (rate g c p) (n p) (initial b g) w p = m p
  gauge : ∀ p ∈ band g c, ∀ j, p.2.2 = polar j 0 → 0 ≤ j → phase g c w p
  start : ∀ p ∈ band g c, p.1 = 0 → w p = 0 ∧ n p = 0

abbrev Solved (g : Geometry) (v : Data) (m : Point → ℝ) (w : Data) (n : Point → ℝ) :=
  Result b (unitBand g c) (normalize g v) (divide g m) w n

include h hg

lemma normalized (hs : Source b g v m) : ∃ w n, Solved b g v m w n := by
  have hu := unit_domain hg c
  exact PhaseModel.correction b h hu (normalize_family hg hs.family.family)
    (divide_target hg ⟨hs.target.toBasic,hs.axis⟩) (fun p hp _ =>
      compatibility hg (primary_family b h hu) hs.family.family hp
        (hs.orthogonal _ (up_mem hp)))

lemma equation_restore (hr : Solved b g v m w n) (hp : p ∈ band g c) (s : ℝ) :
    linear (rate g c p) (speedUp g n p) (upper g c) (initial b g) (restore g w) p s = v p s := by
  rw [rate,initial,linear_restore hg (primary_family b h (unit_domain hg c)) hr.family _ _ hp,
    hr.equation _ (down_mem hp),undo g v hp.1]

lemma flux_restore (hr : Solved b g v m w n) (hp : p ∈ band g c) :
    variation (rate g c p) (speedUp g n p) (initial b g) (restore g w) p = m p := by
  rw [rate,initial,variation_restore hg (primary_family b h (unit_domain hg c)) hr.family _ _ hp,
    hr.flux _ (down_mem hp),divide,up_down hp.1,
    show length g (down g p) = length g p from rfl,
    mul_inv_cancel_left₀ (pow_ne_zero _ (length_pos hp.1).ne')]

end Tangential.PhaseScale
