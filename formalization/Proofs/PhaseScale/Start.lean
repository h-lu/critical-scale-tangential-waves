module
public import Proofs.PhaseScale.Identities

/-! The leading equation, averaged action and agreement with the prescribed path. -/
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

def initial (g : Geometry) : Data := restore g (primary b)
def rate (g : Geometry) (c : Cells) := speedUp g (frequency c)

lemma initial_eq (hp : p ∈ band g c) : initial b g p = lead b g p := by
  funext s
  rw [initial,restore,square (g:=g) (p:=p) hp.1]
  rfl

lemma rate_eq (hp : p ∈ band g c) : rate g c p = principal g c p := by
  rw [rate,speedUp,PhaseModel.frequency,speed,down_action (p:=p) (g:=g) hp.1,fourth hp.1]
  rfl

lemma start_constant (g : Geometry) (Z : Pt) (y : ℝ) :
    initial b g (0,y,Z) = initial b g (0,0,Z) ∧ rate g c (0,y,Z) = rate g c (0,0,Z) := by
  constructor
  · funext s
    simp [initial,restore,length,scale,base,PhasePath.slope,Geometry.slopePath,down,localZ,amp,primary,place]
  simp [length,scale,base,PhasePath.slope,Geometry.slopePath,rate,speedUp,down,localZ,amp,PhaseModel.frequency,place]

include hg

lemma initial_period (p : Point) : initial b g (translated g p) = initial b g p := by
  funext s
  simp only [initial,restore,length,scale,base,PhasePath.slope,translated,down,localZ,amp,
    primary,place,slope_period hg]

lemma rate_period (c : Cells) (p : Point) : rate g c (translated g p) = rate g c p := by
  simp only [rate,speedUp,length,scale,base,PhasePath.slope,translated,down,localZ,amp,
    PhaseModel.frequency,place,slope_period hg]

lemma translate_mem (p : Point) (c : Cells) : translated g p ∈ band g c ↔ p ∈ band g c := by
  simp only [band,translated,mem_ofPred_eq,slope_period hg]

include h

lemma initial_regular : Regular g c (initial b g) :=
  ⟨restore_family hg (primary_family b h (unit_domain hg c)),initial_period b hg⟩

lemma rate_basic : Basic (band g c) (rate g c) :=
  speed_basic hg (frequency_basic h (unit_domain hg c))

lemma equation (hp : p ∈ band g c) (s : ℝ) :
    -dn (dn (initial b g)) p s - rate g c p ^ 2 * theta (theta (initial b g)) p s +
      2*upper g c p s*initial b g p s = (initial b g p s)^2 := by
  have hu := unit_domain hg c
  have he := PhaseModel.equation b h hu (down_mem hp) (length g p*s)
  simp only [initial,rate,normal_two,angular_two hg (primary_family b h hu) hp,speedUp,
    upper,restore,stretchLine]
  linear_combination length g p ^ 4 * he

lemma flux (hp : p ∈ band g c) :
    rate g c p * mean (theta (initial b g)) (theta (initial b g)) p = action p.2.2 := by
  have hu := unit_domain hg c
  have ha := primary_family b h hu
  have he := PhaseModel.flux b h hu (down_mem hp)
  rw [initial,rate,speedUp,mean_angular hg ha ha hp,
    show ∀ a k m : ℝ, a*k*(a^3*m) = a^4*(k*m) by intros; ring,he,down_action hp.1,
    mul_div_cancel₀ _ (pow_ne_zero _ (length_pos hp.1).ne')]

end Tangential.PhaseScale
