module
public import Proofs.Certificate.Legal

/-! A compactly truncated classical comparison is twice continuously
differentiable if the full two-jet vanishes at the cut. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Field} {c : ℝ} {f : Pt → E}

def clip (r : Field) (c : ℝ) (f : Pt → E) (p : Pt) := if r p ≤ c then f p else 0

omit [NormedSpace ℝ E] in
lemma clip_cont (hr : Continuous r) (hf : Continuous f) (he : ∀ p, r p = c → f p = 0) :
    Continuous (clip r c f) :=
  Continuous.if (p:=fun p => r p ≤ c)
    (fun p hp => he p (frontier_le_subset_eq hr continuous_const hp)) hf continuous_const

lemma clip_D (hr : Continuous r) (hf : Differentiable ℝ f)
    (he : ∀ p, r p = c → f p = 0) (hd : ∀ p, r p = c → fderiv ℝ f p = 0) (p : Pt) :
    HasFDerivAt (clip r c f) (clip r c (fderiv ℝ f) p) p := by
  rcases lt_trichotomy (r p) c with hp|hp|hp
  · rw [clip,ite_eq_left hp.le]
    refine (hf p).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact ite_eq_left (le_of_lt hq)
  · rw [clip,ite_eq_left hp.le,hd _ hp,← hasFDerivWithinAt_univ,
      ← union_compl_self {x | r x ≤ c}]
    refine HasFDerivWithinAt.union ?_ ?_
    · rw [← hd _ hp]
      exact (hf p).hasFDerivAt.hasFDerivWithinAt.congr (fun _ h => ite_eq_left h) (ite_eq_left hp.le)
    · exact (hasFDerivAt_const (𝕜:=ℝ) (0:E) p).hasFDerivWithinAt.congr
        (fun _ h => ite_eq_right h) ((ite_eq_left hp.le).trans (he _ hp))
  rw [clip,ite_eq_right hp.not_ge]
  refine (hasFDerivAt_const (𝕜:=ℝ) (0:E) p).congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  exact ite_eq_right (not_le.mpr hq)

structure Vanishes (r : Field) (c : ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ 2 f
  zero : ∀ p, r p = c → f p = 0
  first : ∀ p, r p = c → fderiv ℝ f p = 0
  second : ∀ p, r p = c → fderiv ℝ (fderiv ℝ f) p = 0

namespace Vanishes
variable {F : Field} (h : Vanishes r c F)
include h

lemma smooth_clip (hr : Continuous r) : ContDiff ℝ 2 (clip r c F) := by
  have h₁ := h.smooth.fderiv_right (m:=1) (by decide)
  have h₂ := h₁.fderiv_right (m:=0) (by decide)
  have a := clip_D hr (h.smooth.differentiable (by decide)) h.zero h.first
  have b := clip_D hr (h₁.differentiable (by decide)) h.first h.second
  rw [show (2:ℕ∞ω) = 1+1 by rfl,contDiff_succ_iff_fderiv,fderiv_eq a]
  refine ⟨fun p => (a p).differentiableAt,by simp,?_⟩
  rw [show (1:ℕ∞ω) = 0+1 by rfl,contDiff_succ_iff_fderiv,fderiv_eq b,contDiff_zero]
  exact ⟨fun p => (b p).differentiableAt,by simp,clip_cont hr h₂.continuous h.second⟩

lemma partial_clip (hr : Continuous r) (p v : Pt) :
    fderiv ℝ (clip r c F) p v = clip r c (fun x => fderiv ℝ F x v) p := by
  rw [(clip_D hr (h.smooth.differentiable (by decide)) h.zero h.first p).fderiv]
  unfold clip
  split <;> rfl

end Vanishes
end Tangential.Certificate
