module
public import Proofs.GrowingLine.Total

/-! Every controlled weak field for a line state has only the lowest normal component. -/
@[expose] public noncomputable section
namespace Tangential.GrowingLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingAxis GrowingWeak GrowingODE

variable {c : Cells} {V φ : Line} {W : Field} {v : Double} {a b η ν : ℝ}

lemma normalized (hc : c.Lines) (h : (∫ t, φ t ^ 2) = 1) :
    coeff (axis c φ) (axis c φ) = 1 := by
  rw [coeff_scale hc]
  simpa only [coeff,← sq] using h

lemma resolve (hc : c.Lines) (hV : MatchedLine V) (hu : Confines V)
    (hU : potential c W = liftLine (fieldV c V))
    (hs : LineSpectrum V a φ) (hb : Separated c V φ a b) (hn : 0 < ν) (ha : ν^2 < b)
    (h : WeakZero c W (liftLine (axis c φ)) η v)
    (hg : Controlled v.1.1 (fun t => ν * |t|)) :
    ∃ q : Line, Scalar (a/c.v₀) q ∧ q ≠ 0 ∧
      tensor (axis c φ) q =ᵐ[volume] v.1.1 ∧
      (Controlled v.1.1 (fun t => ν*t) → Slow q (fun t => ν*t)) := by
  obtain ⟨l,e,hi,_,rfl,_,rfl,_,hm,_,ht⟩ := hs
  have he i hi := normal_mode hc hV hu (hm i hi).1
  have hh i hi := normalized hc (hm i hi).2
  have h1 := he 1 le_rfl
  have hd (i) (hi' : 1 < i) : l 1 < l i := hi (by simp) (mem_Ici.mpr hi'.le) hi'
  have h2 (i) (hi' : 1 < i) : coeff (axis c (e i)) (axis c (e 1)) = 0 := by
    rw [coeff_scale hc]
    exact (hm 1 le_rfl).1.orthogonal (hm i hi'.le).1 hu (hd i hi').ne
  have h3 (i) (hi' : 1 < i) : coeff (axis c (e 1)) (axis c (e i)) = 0 := by
    rw [coeff_scale hc]
    exact (hm i hi'.le).1.orthogonal (hm 1 le_rfl).1 hu (hd i hi').ne'
  obtain ⟨q,hq,hq'⟩ := scalar_mode h hU h1 (hh 1 le_rfl) (cont hV c) h1 (Or.inl rfl)
  have ho (i) (hi' : 1 < i) : moment v.1.1 (axis c (e i)) =ᵐ[volume] 0 := by
    have hs := he i hi'.le
    obtain ⟨p,hp,hp'⟩ := scalar_mode h hU h1 (hh 1 le_rfl) (cont hV c) hs (Or.inr (h3 i hi'))
    have h4 : b ≤ l i/c.v₀ := by
      by_contra! ht
      have hl := (hb.2.2 (redo hc (hm i hi'.le).1) ht).1
      exact ((div_lt_div_iff_of_pos_right hc.v₀_pos).mpr (hd i hi')).ne' hl
    have hs' := slow (val h.1) hs.val (hh i hi'.le) hp hp' hg
    exact hp.trans (EventuallyEq.of_eq (GrowingODE.higher_zero hp' hs' hn.le (ha.trans_le h4)))
  have hf := recover hc ht (fun i hi' => (he i hi').val) (hh 1 le_rfl) h2
    (val h.1) h1.smooth.continuous hq'.1.continuous hq ho
  refine ⟨q,hq',?_,hf.symm,slow (val h.1) h1.val (hh 1 le_rfl) hq hq'⟩
  intro hz
  apply h.2.2.2.1
  exact hf.trans (EventuallyEq.of_eq (by ext; simp [tensor,hz]))

end Tangential.GrowingLine

