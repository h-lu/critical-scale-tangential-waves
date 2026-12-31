module
public import Proofs.CapDrift.Wronskian

/-! Differentiating the profile and momentum in a Cartesian phase direction. -/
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

def column (d : Built g c A I₀) (h : ℝ) (p q : Point) : Pair :=
  (step q (pos d h) p,step q (mom d h) p)

def tangent (d : Built g c A I₀) (h : ℝ) (p q : Point) : Pair :=
  (step q (vary (direction d h) (pos d h)) p,step q (vary (direction d h) (mom d h)) p)

def flux (d : Built g c A I₀) (h : ℝ) (p q : Point) := step q (normal d h) p
def error (d : Built g c A I₀) (h : ℝ) (p : Point) (s : ℝ) :=
  PhaseDefect.physical d h (p.1,p.2.1,s,p.2.2)
def errorD (d : Built g c A I₀) (h : ℝ) (p q : Point) (s : ℝ) :=
  fderiv ℝ (PhaseDefect.physical d h) (p.1,p.2.1,s,p.2.2) (insert q)

def Good (d : Built g c A I₀) (h : ℝ) :=
  ∀ p ∈ zone I₀, ∀ s, DifferentiableAt ℝ (PhaseDefect.physical d h) (p.1,p.2.1,s,p.2.2)

lemma good (d : Built g c A I₀) : ∀ᶠ h in 𝓝[>] (0:ℝ), Good d h := by
  filter_upwards [(PhaseDefect.force d 0).reg] with h he p hp s using
    (he (p.1,p.2.1,s,p.2.2) hp).differentiableAt (by simp)

lemma derivative_step {L : Set Point} {U : Data} (hu : Family L U) (hp : p ∈ L)
    (q : Point) (s : ℝ) :
    deriv (step q U p) s = step q (dn U) p s :=
  (hu.normal.next hu.param hu.d.param q p hp s).deriv

lemma plus_step {L : Set Point} {U V : Data} (hu : Family L U) (hv : Family L V)
    (hp : p ∈ L) (q : Point) (s : ℝ) :
    step q (U+V) p s = step q U p s + step q V p s :=
  DFunLike.congr_fun ((hu.param.base.diff hp s).hasFDerivAt.add
    (hv.param.base.diff hp s).hasFDerivAt).fderiv q

variable (hh : d.Valid h) (hp : p ∈ zone I₀)
include hh hp

lemma column_sq (q : Point) : squarePair (column d h p q) :=
  ⟨PhaseLine.square (p:=p) ((profile d hh).next q).param (zone_patch d hp),
    PhaseLine.square (p:=p) ((momentum d hh).next q).param (zone_patch d hp)⟩

lemma tangent_sq (q : Point) : squarePair (tangent d h p q) :=
  ⟨PhaseLine.square (p:=p) (((profile d hh).field (regular_speed d hh)).next q).param (zone_patch d hp),
    PhaseLine.square (p:=p) (((momentum d hh).field (regular_speed d hh)).next q).param (zone_patch d hp)⟩

lemma column_side (hx : q.1 = 0) (hy : q.2.1 = 0) :
    Side (metric d h p) (column d h p q) (flux d h p q) := by
  have ht := zone_patch d hp
  refine ⟨track (p:=p) ((profile d hh).next q) ht,track (p:=p) ((normal_family d hh).next q) ht,fun s => ?_⟩
  rw [column,derivative_step (U:=pos d h) (profile d hh) ht]
  exact normal_parallel d hh p ht q hx hy s

lemma tangent_first (hx : q.1 = 0) (hy : q.2.1 = 0) (s : ℝ) :
    (tangent d h p q).1 s = metric d h p s * (column d h p q).2 s :=
  parallel ((profile d hh).field (regular_speed d hh)) (momentum d hh)
    (fixed_metric d h) (velocity d hh) p (zone_patch d hp) q hx hy s

lemma tangent_second (hg : Good d h) (hx : q.1 = 0) (hy : q.2.1 = 0) (s : ℝ) :
    (tangent d h p q).2 s = PhaseSection.multiplier d h p s * (column d h p q).1 s -
      errorD d h p q s - deriv (flux d h p q) s := by
  have ht := zone_patch d hp
  have ha := accel_d d hh ht hx hy (hg _ hp s)
  rw [accel,plus_step (U:=vary (direction d h) (mom d h)) ((momentum d hh).field (regular_speed d hh)) (normal_family d hh).d ht] at ha
  rw [flux,derivative_step (normal_family d hh) ht]
  exact eq_sub_of_add_eq ha

end Tangential.CapDrift
