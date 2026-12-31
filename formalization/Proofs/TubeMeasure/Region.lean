module
public import Proofs.TubeMeasure.Determinant
public import Proofs.Decay.Distance

/-! A single arclength period and the full covering strip map to the open inner tube. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

def normalSet (g : Geometry) (h : ℝ) := {s : ℝ | |h*s| < g.r₀}
def cover (g : Geometry) (h : ℝ) := {p : Pt | |h*p.2| < g.r₀}
def panel (g : Geometry) (h : ℝ) := Ico 0 g.ell ×ˢ normalSet g h
def zone (g : Geometry) := {x | g.distCurve x < g.r₀}
def outside (g : Geometry) := {x ∈ g.Ω | g.r₀ ≤ g.distCurve x}

structure Tube (g : Geometry) (h : ℝ) : Prop where
  geo : g.Admissible
  pos : 0 < h

variable {g : Geometry} {h : ℝ} {p q : Pt}

lemma panel_subset : panel g h ⊆ cover g h := fun _ hp => hp.2
lemma normal_open : IsOpen (normalSet g h) :=
  isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
lemma cover_open : IsOpen (cover g h) :=
  isOpen_lt (continuous_const.mul continuous_snd).abs continuous_const
lemma panel_measurable : MeasurableSet (panel g h) :=
  measurableSet_Ico.prod normal_open.measurableSet

lemma zone_open (hg : g.Admissible) : IsOpen (zone g) :=
  isOpen_lt (Wall.Decay.distance_cont hg) continuous_const

lemma outside_measurable (hg : g.Admissible) : MeasurableSet (outside g) :=
  hg.isOpen.measurableSet.inter (isClosed_le continuous_const
    (Wall.Decay.distance_cont hg)).measurableSet

lemma facts (hg : g.Admissible) {y r : ℝ} (hr : |r| ≤ g.r₀) :
    g.tube y r ∈ g.Ω ∧ g.distCurve (g.tube y r) = |r| ∧
    Real.sign (g.q (g.tube y r)) = Real.sign r ∧ 0 < 1+g.curvature y*r ∧
    ∀ t, mag (g.tube y r-g.γ t) = |r| → SameAngle g.ell y t := by
  obtain ⟨_,_,hh,hg,_⟩ := hg.tubular
  exact hg _ _ (hr.trans_lt hh)

lemma distance (hg : g.Admissible) (hp : p ∈ cover g h) :
    g.distCurve (chart g h p) = |h*p.2| :=
  (facts hg (show |h*p.2| < g.r₀ from hp).le).2.1

lemma maps (hg : g.Admissible) : MapsTo (chart g h) (cover g h) (zone g) :=
  fun _ hp => (distance hg hp).trans_lt hp

lemma factor_pos (hg : g.Admissible) (hp : p ∈ cover g h) :
    0 < factor g h p := by
  rw [factor,mul_assoc]
  exact (facts hg (show |h*p.2| < g.r₀ from hp).le).2.2.2.1

lemma zone_subset (hg : g.Admissible) : zone g ⊆ g.Ω := by
  intro x hx
  obtain ⟨y,r,he,hr⟩ := hg.frame.represent x
  rw [he]
  exact (facts hg (hr.trans_lt hx).le).1

lemma partition (hg : g.Admissible) : g.Ω = zone g ∪ outside g := by
  ext x
  constructor
  · intro hx
    exact (lt_or_ge (g.distCurve x) g.r₀).imp id (fun h => ⟨hx,h⟩)
  exact fun hx => hx.elim (fun h => zone_subset hg h) And.left

lemma separate (g : Geometry) : Disjoint (zone g) (outside g) :=
  disjoint_left.mpr fun _ hx hy => hy.2.not_gt hx

end Tangential.TubeMeasure
