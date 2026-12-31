module
public import Proofs.NeumannGap.Nodes

/-! A downward zero with an increasing forcing ratio would give two nonpositive directions. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {U f g k : Line} {t l : ℝ}

lemma trim_sep {S T : Set ℝ} (h : Disjoint S T) : separate (trim f S) (trim f T) := by
  intro s
  by_cases hs : s ∈ S
  · have ht := disjoint_left.mp h hs
    exact Or.inr (by simp [trim,ht])
  exact Or.inl (by simp [trim,hs])

lemma Index.forbid (hi : Index U) (h : Regular f) (hc : Integrable (cost U f))
    (ht : 0 < t) (hz : f t = 0) (hd : deriv f t < 0)
    (hl : ∀ s ∈ Ioo 0 t, 0 < f s → residual U f s ≤ 0)
    (hr : ∀ s ∈ Ioi t, f s < 0 → 0 ≤ residual U f s) : False := by
  obtain ⟨x,y,hx,hy,hp,hn⟩ := flanks h ht hz hd
  obtain ⟨a,ha,hat,hab,h₁⟩ := left_interval h.diff.continuous hx hp
  have hu := finite_piece h ha hat hab hz hc (fun s hs => (h₁ s hs).ne')
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg (hl s ⟨ha.trans_lt hs.1,hs.2⟩ (h₁ s hs)) (h₁ s hs).le)
  rcases right_interval h.diff.continuous hy hn with ⟨b,hb,he,h₂⟩|h₂
  · have hv := finite_piece h ht.le hb (Or.inl hz) he hc (fun s hs => (h₂ s hs).ne)
      (fun s hs => mul_nonpos_of_nonneg_of_nonpos (hr s hs.1 (h₂ s hs)) (h₂ s hs).le)
    exact hi.excludes hu hv (trim_sep (disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_ge h₂.1.le)))
  have hv := infinite_piece h ht.le hz hc (fun s hs => (h₂ s hs).ne)
    (fun s hs => mul_nonpos_of_nonneg_of_nonpos (hr s hs (h₂ s hs)) (h₂ s hs).le)
  exact hi.excludes hu hv (trim_sep (disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_ge (mem_Ioi.mp h₂).le)))

lemma Regular.cost_int {A : LineForm.Weight} {d : ℝ} (h : Regular f) (hs : Shift U A d) :
    Integrable (cost U f) := h.size.dsq.add (hs.integrable _ h.size)

lemma Index.forbid_shift {A : LineForm.Weight} {d : ℝ} (hi : Index U) (hs : Shift U A d)
    (h : Regular f) (ht : 0 < t) (hz : f t = 0) (hd : deriv f t < 0) (hl : l ≤ 0)
    (he : ∀ s, residual U f s = l * f s + g s)
    (h₁ : ∀ s ∈ Ioo 0 t, g s ≤ 0) (h₂ : ∀ s ∈ Ioi t, 0 ≤ g s) : False := by
  refine hi.forbid h (h.cost_int hs) ht hz hd ?_ ?_
  · intro s h hp
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hl hp.le) (h₁ s h)
  intro s h hn
  rw [he]
  exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos hl hn.le) (h₂ s h)

end Tangential.NeumannGap

