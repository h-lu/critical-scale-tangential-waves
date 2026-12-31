module
public import Proofs.CapDrift.Column

/-! The position, momentum and normal flux of the difference with the moving section. -/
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

def base (h t : ℝ) (Z : Pt) : Point := (1,h*t,Z)
def gap (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) : Pair :=
  d.approx.X g h f t - d.approx.sectionAt g h 1 (h*t) Z

def normalGap (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) : Line :=
  (fun s => CapField.normal (CapField.metric d h) (CapField.value d h f) (t,s)) -
    normal d h (base h t Z)

def physicalD (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) : Pair :=
  (fun s => dx (CapField.value d h f) (t,s),
   fun s => dx (CapField.momentum (CapField.metric d h) (CapField.value d h f)) (t,s))

def gapD (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) :=
  physicalD d h f t - column d h (base h t Z) (direction d h (base h t Z))

def forcing (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) (s : ℝ) :=
  error d h (base h t Z) s - CapField.defects d h f (t,s) -
    metric d h (base h t Z) s * (gap d h f t Z).1 s ^ 2

lemma gap_first_eq (d : Built g c A I₀) (h : ℝ) (f : Field) (t : ℝ) (Z : Pt) (s : ℝ) :
    (gap d h f t Z).1 s = CapField.value d h f (t,s) - d.W h (1,h*t,s,Z) := rfl

lemma deriv_sub_line {u v : Line} (hu : Track u (deriv u)) (hv : Track v (deriv v)) :
    deriv (u-v) = deriv u - deriv v :=
  funext fun s => ((hu.has s).sub (hv.has s)).deriv

lemma Track.subtract {a b : Line} (ha : Track a (deriv a)) (hb : Track b (deriv b)) :
    Track (a-b) (deriv (a-b)) := by
  rw [deriv_sub_line ha hb]
  exact ha.sub hb

variable (hh : d.Valid h) (hf : ContDiffOn ℝ ∞ f g.closed)
include hh hf

lemma normal_family_true :
    Family univ (CapField.slice (CapField.normal (CapField.metric d h) (CapField.value d h f))) := by
  apply CapField.sliced (R:=1/√h)
    ((CapField.metric_smooth hh).mul (dy_smooth (CapField.reg hh hf)))
  intro x hx
  simp only [(TubeLap.dy_congr (CapField.gone hh hx f)).eq_of_nhds,dy_zero,Pi.zero_apply,mul_zero]

lemma physicalD_sq (t : ℝ) : squarePair (physicalD d h f t) := by
  have hu := (CapField.value_family hh hf).next (1,0,0)
  have hv := (CapField.speed_family hh hf).next (1,0,0)
  have hx := PhaseLine.square hu.param (mem_univ (t,0,0))
  have hy := PhaseLine.square hv.param (mem_univ (t,0,0))
  rw [CapField.time_step (CapField.reg hh hf)] at hx
  rw [CapField.time_step (CapField.speed_smooth hh (CapField.reg hh hf))] at hy
  exact ⟨hx,hy⟩

variable (hz : action Z ≤ I₀)
include hz

lemma gap_sq (t : ℝ) : squarePair (gap d h f t Z) :=
  CapSpace.difference ((CapField.regular hh hf).square t) (sheet_sq hh (in_zone (h*t) hz))

lemma gap_space (t : ℝ) : toSpace (gap d h f t Z) = CapProject.read d h f t -
    sheet d h (base h t Z) :=
  CapSpace.pair_sub ((CapField.regular hh hf).square t) (sheet_sq hh (in_zone (h*t) hz))

lemma gapD_sq (t : ℝ) : squarePair (gapD d h f t Z) :=
  CapSpace.difference (physicalD_sq hh hf t) (column_sq hh (in_zone (h*t) hz) (direction d h (base h t Z)))

lemma gapD_space (t : ℝ) : toSpace (gapD d h f t Z) = toSpace (physicalD d h f t) -
    col d h (direction d h (base h t Z)) (base h t Z) :=
  CapSpace.pair_sub (physicalD_sq hh hf t) (column_sq hh (in_zone (h*t) hz) (direction d h (base h t Z)))

lemma gap_side (t : ℝ) :
    Side (metric d h (base h t Z)) (gap d h f t Z) (normalGap d h f t Z) := by
  have hp := zone_patch d (in_zone (h*t) hz)
  have hu := track (CapField.value_family hh hf) (mem_univ (t,0,0))
  have hv := track (profile d hh) hp
  have ha := track (normal_family_true hh hf) (mem_univ (t,0,0))
  have hb := track (normal_family d hh) hp
  refine ⟨hu.subtract hv,ha.subtract hb,fun s => ?_⟩
  change _ = _ * deriv (CapField.slice (CapField.value d h f) (t,0,0) -
    PhaseInterior.read (d.approx.W h) (1,h*t,Z)) s
  rw [deriv_sub_line hu hv,Pi.sub_apply,mul_sub]
  rfl

end Tangential.CapDrift
