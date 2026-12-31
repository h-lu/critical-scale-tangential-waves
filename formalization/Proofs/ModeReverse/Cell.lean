module
public import Proofs.ModeWeight.Weights
public import Proofs.Ends.Mirror
public import Proofs.Data.Reverse

/-! Reversal of the tangential coordinate on matched profiles and their stresses. -/
@[expose] public noncomputable section
namespace Tangential.ModeReverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data ModeWeak ModeWeight

variable {c : Cells} {f u r R W φ : Field} {a η : ℝ} {σ : Line}

lemma invol (f : Field) : rev (rev f) = f := by
  ext; simp only [rev,neg_neg]

lemma mirror (f : Field) : rev f = f ∘ Ends.R 0 := by
  ext; simp [rev,Ends.R]

lemma regular {k : ℕ∞ω} (hf : ContDiff ℝ k f) : ContDiff ℝ k (rev f) :=
  hf.comp (contDiff_fst.prodMk contDiff_snd.neg)

lemma x (f : Field) : dx (rev f) = rev (dx f) := rfl

lemma y (hf : Differentiable ℝ f) : dy (rev f) = (-1:ℝ) • rev (dy f) := by
  funext p
  have h := ((slice_y hf (p.1,-p.2)).comp p.2 (hasDerivAt_id' p.2).neg).deriv
  rw [mul_comm] at h
  exact h

lemma yy (hf : ContDiff ℝ 2 f) : dy (dy (rev f)) = rev (dy (dy f)) := by
  rw [y (hf.differentiable (by decide)),dy_smul,y (diff_dy hf),smul_smul,neg_mul_neg,
    one_mul,one_smul]

lemma matched (hc : c.Lines) (hw : Matched (c.U W)) : Matched (c.U (rev W)) := by
  rw [hc.matched_iff]
  rcases (hc.matched_iff _).mp hw with rfl|h
  · exact Or.inl rfl
  obtain ⟨B,hB⟩ := h.2.1
  refine Or.inr ⟨⟨regular h.1.1,fun x => ?_⟩,⟨B,fun x _ => hB (x.1,-x.2) trivial⟩,
    fun x => h.2.2 _⟩
  rw [rev_lap h.1.1]
  exact h.1.2 _

lemma stress (hc : c.Lines) (hw : Matched (c.U W)) :
    c.stress (rev W) 0 = c.stress W 0 := by
  rcases (hc.matched_iff _).mp hw with rfl|h
  · rfl
  simp only [Cells.stress,x,rev_dy h.1.1,rev,neg_zero,neg_sq]

lemma normalized (c : Cells) (W : Field) : c.normalized (rev W) = rev (c.normalized W) := by
  ext x
  simp only [Cells.normalized,rev,neg_div]

end Tangential.ModeReverse
