module
public import Proofs.PowerRank.Original

/-! Two moments and two independent scalar directions for every translate of the pulse. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}


theorem pulse (e : Model c W R ρ k d) (hw : PositiveCell c.upper W) (hv : Varies W)
    (hx : W = shift c.Q x) : Ready mass e.A k d (scalar R) := by
  obtain ⟨δ,hδ,hq,_⟩ := EvenGap.estimates e.planar one_pos
  obtain ⟨L,hL⟩ := DeformGap.pulse_rank e.planar hq
  have hg := e.planar.1.unitScale_pos
  have h := translation e.planar.1 hw hv e.axis
  obtain ⟨z,hz⟩ := GrowingSym.crest_exists e.planar hw hv e.axis
  refine ready e (mul_pos hδ (sq_pos_of_pos hg)) ?_
  intro E _ b hb
  have hh : E ≤ supported univ := fun _ _ _ hn => (hn trivial).elim
  have hr : Rich e b univ (Fintype.card (Fin 2)) := by
    rw [Fintype.card_fin]
    exact halves e hw h hb hz
  refine ⟨univ,hh,Fin 2,inferInstance,hr,L.comp (original c x),fun f _ hf =>
    transport e.planar.1 hx ?_⟩
  have ha := original_form e.planar.1 f x
  exact hL _ ⟨ha.1,ha.2.1⟩ hf

end Tangential.PowerRank
