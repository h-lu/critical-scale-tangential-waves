module
public import Proofs.GrowingAngle.Physical
public import Proofs.DeformationFull

/-! Lemma 12.2 on the original weak representatives and all deformation parameters. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open Deformation MovingTest GrowingSmooth GrowingFlux GrowthRate
open scoped ContDiff

variable {c : Cells} {W R : Field} {σ : Line}

lemma Deformation.UnitFrame.varies (h : UnitFrame W R) : Varies W := by
  by_contra hv
  have he : dy W = 0 := by
    funext p
    have h0 : (fun t => W (p.1,t)) = fun _ => W (p.1,0) :=
      funext fun t => by_contradiction fun ht => hv ⟨_,_,_,ht⟩
    rw [dy,h0,deriv_const]
    rfl
  exact Frame.nonzero (R := R) (he ▸ h.toFrame)

lemma GrowingLine.varying (hc : c.Planar) (hσ : Choice c σ)
    (hw : PositiveCell c.upper W) (hv : Varies W) :
    GrowingLine.Holds c W (σ (c.stress W 0)) := by
  intro R hr η hη v h hg
  have a := translation hc.1 hw hv hr
  have hh := MovingTest.reduce h a.potential a.axis a.frame.unit
  obtain ⟨D,k⟩ := realize hc.1 hh
  obtain ⟨hp,hn⟩ := GrowingExclude.exclude hc hσ hw hv hr hη h hg k
  refine ⟨D,k.smooth,k.val.symm,hp,hn,?_⟩
  rintro rfl
  have ht := (hσ.le (c.stress W 0)).trans_lt (lt_min_iff.mp hσ.upper.2.1).1
  exact GrowingAngle.physical hc hw hv hr (hσ.allows W R hw hv hr)
    (GrowingExclude.rate_pos hc hσ hw hv hr).le ht hh k hg
    (fun hz => h.2.2.2.1 (k.val.trans (EventuallyEq.of_eq hz)))

theorem Cells.Planar.growing (hc : c.Planar) : Growing c := by
  obtain ⟨σ,hσ⟩ := GrowthRate.choose hc
  refine ⟨σ,hσ.cont,hσ.pos,hσ.upper.1,hσ.upper.2.1,?_⟩
  intro W R hu hr
  change ∀ η ∈ Icc (0:ℝ) 1, ∀ v, WeakZero c W R η v →
    GrowingODE.Controlled v.1.1 (fun z => σ (c.stress W 0)*|z|) →
    ∃ f : Field, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] v.1.1 ∧ GrowthConclusion R f η (σ (c.stress W 0))
  rcases (hc.1.matched_iff _).mp hu with rfl|hw
  · rw [show c.stress 0 0 = 0 by simp [Cells.stress]]
    exact GrowingLine.zero hc.1 hσ.upper R hr
  rcases matched_unit hc hu with he|rfl|⟨_,Z,hZ⟩
  · subst W
    rw [show c.stress 0 0 = 0 by simp [Cells.stress]]
    exact GrowingLine.zero hc.1 hσ.upper R hr
  · exact GrowingLine.lower hc.1 hσ.lower R hr
  exact GrowingLine.varying hc hσ hw hZ.varies R hr

theorem Support.growing_fields : ∃ c : Cells, c.CellTheory ∧
    Deformation.SpectralDeformation c ∧ Deformation.Growing c := by
  obtain ⟨c,F,P,h⟩ := action_data
  exact ⟨c,h.theory,h.planar.deformation,h.planar.growing⟩

end Tangential

