module
public import Proofs.PhaseSection.Induction

/-! Matching the columns and the symplectic pairing in the frozen section identity. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

def phaseDir (v : Pt) : Point := (0,0,v)

lemma col_d (hu : Family U u) (hp : p ∈ U) (v : Pt) (s : ℝ) :
    deriv (fun r : ℝ => u (p.1,p.2.1,p.2.2 + r • v) s) 0 =
    step (phaseDir v) u p s := by
  rcases p with ⟨ρ,y,z⟩
  simpa only [phaseDir,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] using!
    (line hu hp (phaseDir v) s).deriv

variable (d : Built g c A I)

lemma column (ht : d.Valid t) (hp : p ∈ zone I) (v : Pt) :
    d.approx.column g t p.1 p.2.1 p.2.2 v =
    (step (phaseDir v) (pos d t) p,step (phaseDir v) (mom d t) p) := by
  apply Prod.ext
  · exact funext (col_d (profile d ht) (zone_patch d hp) v)
  exact funext (col_d (momentum d ht) (zone_patch d hp) v)

lemma square (ht : d.Valid t) (hp : p ∈ zone I) (v : Pt) :
    squarePair (d.approx.column g t p.1 p.2.1 p.2.2 v) := by
  rw [column d ht hp]
  exact ⟨PhaseLine.square (p:=p) ((profile d ht).next (phaseDir v)).param (zone_patch d hp),
    PhaseLine.square (p:=p) ((momentum d ht).next (phaseDir v)).param (zone_patch d hp)⟩

lemma omega_eq (ht : d.Valid t) (hp : p ∈ zone I) :
    omega (d.approx.column g t p.1 p.2.1 p.2.2 (1,0))
      (d.approx.column g t p.1 p.2.1 p.2.2 (0,1)) = form d t p := by
  rw [column d ht hp,column d ht hp,omega,form,area,total]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change step ex (pos d t) p s * step ey (mom d t) p s -
    step ex (mom d t) p s * step ey (pos d t) p s = _
  rw [PhaseBracket.value,mul_comm (step ex (mom d t) p s)]

theorem identity : d.approx.SectionIdentity g I := by
  apply real_orders
  · intro a b t hab hh ρ hρ y Z hZ
    obtain ⟨hx,hy,he⟩ := hh ρ hρ y Z hZ
    exact ⟨hx,hy,he.trans hab⟩
  intro n
  obtain ⟨C,hC,hb⟩ := (flat_area d n).base
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,hb] with t ht hh ρ hρ y Z hZ
  have hp : (ρ,y,Z) ∈ zone I := ⟨hρ,hZ⟩
  refine ⟨square d ht hp _,square d ht hp _,?_⟩
  have he := hh _ hp
  simp only [weight,zero_mul,exp_zero,one_mul,Pi.add_apply,Pi.one_apply] at he
  rw [← omega_eq d ht hp] at he
  exact he

end Tangential.PhaseSection
