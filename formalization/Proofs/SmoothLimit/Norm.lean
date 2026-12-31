module
public import Proofs.SmoothLimit.Derivative

/-! Pass from the coordinate estimates to the exact multilinear norm used in LocalSmooth. -/
@[expose] public noncomputable section
namespace Tangential.SmoothLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates

def X : ℝ →L[ℝ] (Pt →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
def Y : ℝ →L[ℝ] (Pt →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

variable {F : ℕ → Field} {f : Field}

lemma norm_next (h : ContDiff ℝ ∞ f) (p : Pt) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) f p‖ ≤
      ‖X‖ * ‖iteratedFDeriv ℝ k (dx f) p‖ + ‖Y‖ * ‖iteratedFDeriv ℝ k (dy f) p‖ := by
  have he : fderiv ℝ f = X ∘ dx f + Y ∘ dy f :=
    funext fun x => (Expansion.actual (h.differentiable (by simp)) x).fderiv
  have hx := dx_smooth h
  have hy := dy_smooth h
  rw [← norm_iteratedFDeriv_fderiv,he,iteratedFDeriv_add
    (X.contDiff.comp (hx.of_le (by simp))) (Y.contDiff.comp (hy.of_le (by simp))),
    Pi.add_apply,X.iteratedFDeriv_comp_left hx.contDiffAt (by simp),
    Y.iteratedFDeriv_comp_left hy.contDiffAt (by simp)]
  exact (norm_add_le ..).trans (add_le_add (X.norm_compContinuousMultilinearMap_le _)
    (Y.norm_compContinuousMultilinearMap_le _))

lemma Bounded.tends (h : Bounded F) (hf : Points F f) (k : ℕ)
    {K : Set Pt} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ k (F n - f) x‖ < ε := by
  induction k generalizing F f ε with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply,Real.norm_eq_abs] using h.uniform hf hk hε
  | succ k ih =>
    let δ := ε / (‖X‖+‖Y‖+1)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨hh,hx,hy⟩ := h.next hf
    filter_upwards [ih h.x hx hd,ih h.y hy hd] with n hn hm x he
    refine (norm_next (f:=F n-f) ((h.smooth n).sub (h.regular hf)) x k).trans_lt ?_
    rw [dx_sub ((h.smooth n).differentiable (by simp)) hh,dy_sub ((h.smooth n).differentiable (by simp)) hh]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hn x he).le (norm_nonneg X))
      (mul_le_mul_of_nonneg_left (hm x he).le (norm_nonneg Y))).trans_lt ?_
    have ha : δ*(‖X‖+‖Y‖+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [ha,hd]

theorem Bounded.limit (h : Bounded F) (hf : Points F f) : LocalSmooth F f := by
  refine ⟨h.regular hf,fun k R ε _ hε => ?_⟩
  filter_upwards [h.tends hf k (isCompact_closedBall (0:Pt) R) hε] with n hn p hp
  exact ⟨(h.smooth n).contDiffAt.of_le (by simp),hn p
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_le_mag p).trans hp))⟩

theorem Bounded.extract (h : Bounded F) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f, LocalSmooth (F ∘ σ) f := by
  obtain ⟨σ,f,hσ,_,hf⟩ := h.compact
  exact ⟨σ,hσ,f,(h.subseq hσ.tendsto_atTop).limit hf⟩

end Tangential.SmoothLimit

