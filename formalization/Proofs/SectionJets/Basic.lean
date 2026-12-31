module
public import Proofs.SectionJets.Pick

/-! Normalization, regularity and centered representatives before rescaling. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open GrowthGap
variable {c : Cells} {W R : Field}

lemma lines_decay (hc : c.Lines) : SmoothRapid (liftLine c.φplus) ∧ SmoothRapid (liftLine c.φ) := by
  have hw := hc.deficit.lift hc.isUpper.continuous
  refine ⟨mode_rapid hc.upper_mode.1 hc.1 hc.isUpper.confines (upper Unit hc.isUpper),
    mode_rapid hc.lower_mode.1 hc.2.1 hc.lower_confines ?_⟩
  intro n
  have he : liftLine c.lower = liftLine c.upper - liftLine c.w₀ := by
    ext
    simp [liftLine,Cells.w₀]
  rw [he]
  exact Higher.sub Growth.sub (upper Unit hc.isUpper n)
    ((hw.higher hc.isUpper n).map (fun _ h => h.growth))

lemma Pick.regular (hp : Pick c W R) (hc : c.Lines) :
    ContDiff ℝ ∞ R ∧ (∀ p, 0 < R p) ∧ (∀ z, proj R R z = 1) ∧ DecayOn univ R := by
  have aux {φ : Line} (h : Mode φ) (hf : SmoothRapid (liftLine φ)) :
      ContDiff ℝ ∞ (liftLine φ) ∧ (∀ p, 0 < liftLine φ p) ∧
        (∀ z, proj (liftLine φ) (liftLine φ) z = 1) ∧ DecayOn univ (liftLine φ) := by
    refine ⟨hf.smooth,(fun p => h.pos _),(fun z => ?_),?_⟩
    · simpa only [liftLine,proj,← sq] using h.unit
    simpa only [Scaled,DecayOn,one_mul] using hf.scaled univ
  rcases hp with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,h⟩
  · exact aux (TailAxis.mode hc) (lines_decay hc).1
  · exact aux (SmallAxis.mode hc) (lines_decay hc).2
  exact ⟨h.smooth,h.pos,h.unit,h.decay⟩

lemma centered (hc : c.Planar) (hw : PositiveCell c.upper W) (hr : UnitFrame W R) :
    ∃ X A z, Base c X ∧ UnitFrame X A ∧ W = shift X z ∧ R = shift A z := by
  have hh : ∃ X z, Base c X ∧ W = shift X z := by
    rcases matched_cases hc ((hc.1.matched_iff _).mpr (.inr hw)) with he|he|⟨a,he⟩|⟨L,hL,a,he⟩
    · subst W
      exact ((hw.2.2 (0,0)).ne' rfl).elim
    · subst W
      exact (Frame.nonzero (R:=R) (dy_line _ ▸ hr.toFrame)).elim
    · exact ⟨_,a,.inl rfl,he⟩
    exact ⟨_,a,.inr ⟨L,(hc.2.2.2.2.1.1 L hL).1⟩,he⟩
  obtain ⟨X,z,hX,rfl⟩ := hh
  obtain ⟨A,hA⟩ := hX.unit hc
  have ht := hA.shift ((hX.cell hc).smooth hc.1.isUpper) z
  exact ⟨X,A,z,hX,hA,rfl,hr.toFrame.unique ht.toFrame⟩

end Tangential.SectionJets
