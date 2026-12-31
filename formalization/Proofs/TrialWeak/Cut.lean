module
public import Proofs.Rectangle.Panels
public import Proofs.Ends.Cut
public import Waves.Trials

/-! Cutting off the cosine flux on the open unit square. -/
@[expose] public noncomputable section
namespace Tangential.TrialWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rect Ends

def box : Set Pt := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

def cut (ε x : ℝ) := ramp ε x * ramp ε (1-x)

lemma cut_smooth (ε : ℝ) : ContDiff ℝ ∞ (cut ε) :=
  (ramp_reg _).mul ((ramp_reg ε).comp (contDiff_const.sub contDiff_id))

lemma cut_bound (ε x : ℝ) : |cut ε x| ≤ 1 := by
  rw [cut,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_abs ..)).trans (ramp_abs ..)

lemma cut_deriv (ε x : ℝ) :
    deriv (cut ε) x = deriv (ramp ε) x * ramp ε (1-x) -
      ramp ε x * deriv (ramp ε) (1-x) := by
  have h (t : ℝ) := ((ramp_reg ε).differentiable (by simp) t).hasDerivAt
  have hh := ((h x).mul ((h (1-x)).comp x ((hasDerivAt_id' x).const_sub 1))).deriv
  change deriv (cut ε) x = _ at hh
  rw [hh]
  simp [sub_eq_add_neg]

lemma cut_one {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, cut (rate n) x = 1 ∧ deriv (cut (rate n)) x = 0 := by
  filter_upwards [rate_lim.eventually (gt_mem_nhds hx.1),
    rate_lim.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n h₁ h₂
  have he := rate_pos n
  rw [cut_deriv,cut,rampD_off he (.inr h₁.le),rampD_off he (.inr h₂.le),
    ramp_right he (show 3*rate n/4 ≤ x by linarith),
    ramp_right he (show 3*rate n/4 ≤ 1-x by linarith)]
  norm_num

def trim (ε : ℝ) (f : Field) : Field := f * tensor (cut ε) (cut ε)

lemma trimmed {ε : ℝ} (he : 0 < ε) {f : Field} (hf : ContDiff ℝ ∞ f) :
    testOn box (trim ε f) := by
  let S := Icc (ε/4) (1-ε/4)
  have hS : IsCompact (S ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  have h (x : ℝ) (hx : cut ε x ≠ 0) : x ∈ S := by
    have hz := mul_ne_zero_iff.mp hx
    exact ⟨le_of_not_ge fun hs => hz.1 (ramp_left he hs),
      le_of_not_ge fun hs => hz.2 (ramp_left he (by linarith))⟩
  have ht : tsupport (trim ε f) ⊆ S ×ˢ S := by
    refine closure_minimal ?_ hS.isClosed
    intro x hx
    have hx' : f x * (cut ε x.1 * cut ε x.2) ≠ 0 := hx
    have hy := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx').2
    exact ⟨h _ hy.1,h _ hy.2⟩
  have hs : S ⊆ Ioo (0:ℝ) 1 :=
    Icc_subset_Ioo (by positivity) (by linarith)
  exact ⟨hf.mul (((cut_smooth ε).comp contDiff_fst).mul ((cut_smooth ε).comp contDiff_snd)),
    hS.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans (prod_mono hs hs)⟩

lemma trim_x {f : Field} (hf : ContDiff ℝ ∞ f) (ε : ℝ) :
    dx (trim ε f) = trim ε (dx f) + f * tensor (deriv (cut ε)) (cut ε) := by
  have h : ContDiff ℝ ∞ (tensor (cut ε) (cut ε)) :=
    ((cut_smooth ε).comp contDiff_fst).mul ((cut_smooth ε).comp contDiff_snd)
  rw [trim,dx_mul (hf.differentiable (by simp)) (h.differentiable (by simp)),dx_tensor]
  rfl

end Tangential.TrialWeak
