module
public import Proofs.Direction.Line

/-! Existence and uniqueness for the exact Direction predicate of the frozen deformation. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


variable {c : Cells} {W R U : Field}

lemma matched_cases (hc : c.Planar) (h : Matched (c.U W)) :
    W = 0 ∨ W = liftLine c.w₀ ∨ Translate W c.Q ∨
      ∃ L : ℝ, c.LStar < L ∧ Translate W (c.W L) := by
  have he := (hc.2.2.2.2.2.1 _).mp h
  have hh : liftLine c.upper - c.U W = W := sub_sub_cancel _ _
  rw [hh] at he
  rcases he with e|e|he
  · exact Or.inl (by rw [← hh,e,sub_self])
  · exact Or.inr (Or.inl (by rw [← hh,e]; rfl))
  exact Or.inr (Or.inr he)

lemma matched_unit (hc : c.Planar) (h : Matched (c.U W)) :
    W = 0 ∨ W = liftLine c.w₀ ∨ (ContDiff ℝ ∞ W ∧ ∃ R, UnitFrame W R) := by
  rcases matched_cases hc h with h|h|⟨a,rfl⟩|⟨L,hL,a,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hq := hc.2.2.2.1
    have hf := ((hq.2.1 _).mpr rfl).1.1.smooth hc.1.isUpper
    obtain ⟨_,hr⟩ := unit_pulse hc.1 hq
    exact Or.inr (Or.inr ⟨smooth_shift hf a,_,hr.shift hf a⟩)
  · have hw := (hc.2.2.2.2.1.1 L hL).1
    have hf := hw.1.smooth hc.1.isUpper
    obtain ⟨_,hr⟩ := unit_wave hc.1.isUpper hw
    exact Or.inr (Or.inr ⟨smooth_shift hf a,_,hr.shift hf a⟩)

theorem direction_exists (hc : c.Planar) (W : Field) (h : Matched (c.U W)) :
    ∃ R, Direction c W R := by
  rcases matched_unit hc h with rfl|rfl|⟨hf,R,hr⟩
  · exact ⟨_,(line_directions hc.1).1⟩
  · exact ⟨_,(line_directions hc.1).2⟩
  exact ⟨_,hr.direction hc.1 hf⟩

lemma Direction.frame (h : Direction c W R) (hv : Varies W) :
    Frame (dy (c.normalized W)) R :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.2.2.2 hv⟩

lemma Direction.unique (h : Direction c W R) (k : Direction c W U) (hc : c.Planar)
    (hw : Matched (c.U W)) : R = U := by
  by_cases hv : Varies W
  · exact (h.frame hv).unique (k.frame hv)
  rcases matched_unit hc hw with he|he|⟨_,r,hr⟩
  · exact (h.2.2.2.2.1 he).trans (k.2.2.2.2.1 he).symm
  · exact (h.2.2.2.2.2.1 he).trans (k.2.2.2.2.2.1 he).symm
  have he : dy W = 0 := by
    funext p
    have h0 : (fun t => W (p.1,t)) = fun _ => W (p.1,0) :=
      funext fun t => by_contradiction fun ht => hv ⟨_,_,_,ht⟩
    rw [dy,h0,deriv_const]
    rfl
  exact (Frame.nonzero (R := r) (he ▸ hr.toFrame)).elim

end Tangential.Deformation

