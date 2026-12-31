module
public import Proofs.SmoothLimit.Local

/-! Each limit of the two derivatives is identified by the original function limit, without choosing new centers. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

variable {F : ℕ → Field} {f : Field}

namespace Bounded

lemma both (h : Bounded F) (hf : Points F f) :
    ∃ σ : ℕ → ℕ, Differentiable ℝ f ∧
      Points (fun n => dx (F (σ n))) (dx f) ∧ Points (fun n => dy (F (σ n))) (dy f) := by
  obtain ⟨σ,u,hσ,_,hu⟩ := h.x.compact
  obtain ⟨τ,v,hτ,_,hv⟩ := (h.y.subseq hσ.tendsto_atTop).compact
  have hs := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have hx := hu.subseq hτ.tendsto_atTop
  have he := (h.subseq hs).deriv (hf.subseq hs) hx hv
  have hd : Differentiable ℝ f := fun p => (he p).differentiableAt
  have hu' : dx f = u := by
    ext p
    rw [dx_eq (hd p),(he p).fderiv]
    simp [Expansion.differential]
  have hv' : dy f = v := by
    ext p
    rw [dy_eq (hd p),(he p).fderiv]
    simp [Expansion.differential]
  exact ⟨σ ∘ τ,hd,hu'.symm ▸ hx,hv'.symm ▸ hv⟩

lemma next (h : Bounded F) (hf : Points F f) :
    Differentiable ℝ f ∧ Points (fun n => dx (F n)) (dx f) ∧
      Points (fun n => dy (F n)) (dy f) := by
  refine ⟨(h.both hf).choose_spec.1,fun p => ?_,fun p => ?_⟩
  · apply tendsto_of_subseq_tendsto
    intro τ hτ
    obtain ⟨σ,_,hx,_⟩ := (h.subseq hτ).both (hf.subseq hτ)
    exact ⟨σ,hx p⟩
  apply tendsto_of_subseq_tendsto
  intro τ hτ
  obtain ⟨σ,_,_,hy⟩ := (h.subseq hτ).both (hf.subseq hτ)
  exact ⟨σ,hy p⟩

lemma regular (h : Bounded F) (hf : Points F f) : ContDiff ℝ ∞ f := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F f with
  | zero => simpa using (h.next hf).1.continuous
  | succ n ih =>
    obtain ⟨hd,hx,hy⟩ := h.next hf
    have hc : fderiv ℝ f = Expansion.differential (dx f) (dy f) :=
      funext fun p => (Expansion.actual hd p).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,hc]
    exact ⟨hd,by simp,((ih h.x hx).smul contDiff_const).add ((ih h.y hy).smul contDiff_const)⟩

end Bounded

end Tangential.SmoothLimit

