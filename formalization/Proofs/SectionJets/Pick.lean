module
public import Proofs.SectionJets.Interior

/-! Positive unit directions in the original coordinates, including both prescribed line modes. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

open GrowthGap
variable {c : Cells} {W R U : Field}

def Pick (c : Cells) (W R : Field) :=
  (W = 0 ∧ R = liftLine c.φplus) ∨ (W = liftLine c.w₀ ∧ R = liftLine c.φ) ∨
    (PositiveCell c.upper W ∧ UnitFrame W R)

theorem pick (hc : c.Planar) (hw : Matched (c.U W)) : ∃ R, Pick c W R := by
  rcases matched_unit hc hw with h|h|⟨_,r,hr⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · exact ⟨_,.inr (.inl ⟨h,rfl⟩)⟩
  refine ⟨r,.inr (.inr ⟨?_,hr⟩)⟩
  rcases (hc.1.matched_iff _).mp hw with rfl|h
  · exact (Frame.nonzero (R:=r) (dy_zero ▸ hr.toFrame)).elim
  exact h

lemma Pick.matched (hp : Pick c W R) (hc : c.Lines) : Matched (c.U W) := by
  rw [hc.matched_iff]
  rcases hp with ⟨h,_⟩|⟨rfl,_⟩|⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (hc.deficit.lift hc.isUpper.continuous)
  exact Or.inr h

lemma Pick.shift (hp : Pick c W R) (hc : c.Lines) (a : ℝ) :
    Pick c (Tangential.shift W a) (Tangential.shift R a) := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h,h'⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨h.shift a,h'.shift (h.smooth hc.isUpper) a⟩)

lemma rescale_line (c : Cells) (φ : Line) : rescaled c (liftLine φ) = unitLine c φ := by
  ext x
  simp only [unitLine,rescaled,Cells.unitScale,Real.sqrt_inv,Pi.smul_apply,smul_eq_mul,dilate,
    liftLine,div_eq_mul_inv]
  rw [mul_comm _ x.1,mul_comm]

lemma Pick.direction (hp : Pick c W R) (hc : c.Lines) : Direction c W (rescaled c R) := by
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h,h'⟩
  · rw [rescale_line]
    exact (line_directions hc).1
  · rw [rescale_line]
    exact (line_directions hc).2
  exact h'.direction hc (h.smooth hc.isUpper)

lemma Pick.unique (hp : Pick c W R) (hu : Pick c W U) (hc : c.Planar) : R = U := by
  have he := (hp.direction hc.1).unique (hu.direction hc.1) hc (hp.matched hc.1)
  have hn := hc.1.unitScale_pos.ne'
  funext p
  have h := congrFun he (p.1/c.unitScale,p.2/c.unitScale)
  simp only [rescaled,Pi.smul_apply,smul_eq_mul,dilate,mul_div_cancel₀ _ hn] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr hc.1.unitScale_pos).ne' h

end Tangential.SectionJets
