module
public import Proofs.Nodal.Trim

/-! Cut a smooth function down to an open set bounded by zeros. -/
@[expose] public noncomputable section
namespace Tangential.Nodal
open Set MeasureTheory Filter
open scoped Topology ContDiff
variable {f g : Field} {S : Set Pt} {x : Pt} {n : ℕ}

structure Side (S : Set Pt) (f : Field) : Prop where
  smooth : ContDiff ℝ 1 f
  opened : IsOpen S
  boundary : ∀ x ∈ frontier S, f x = 0
  interior : ∀ x ∈ S, f x ≠ 0

def cut (S : Set Pt) (f : Field) (n : ℕ) := S.indicator (trim (rate n) ∘ f)
def dir (e : Pt) (f : Field) : Field := fun x => fderiv ℝ f x e

lemma dir_cont (hf : ContDiff ℝ 1 f) (e : Pt) : Continuous (dir e f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

namespace Side
variable (h : Side S f)
include h

lemma continuous : Continuous (S.indicator f) :=
  continuous_indicator h.boundary h.smooth.continuous.continuousOn

lemma inside (hx : x ∈ S) (n : ℕ) : cut S f n =ᶠ[𝓝 x] (trim (rate n) ∘ f) := by
  filter_upwards [h.opened.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

lemma outside (hx : x ∉ S) (n : ℕ) : cut S f n =ᶠ[𝓝 x] 0 := by
  by_cases hx' : x ∈ closure S
  · have ht := h.boundary x ⟨hx',fun h => hx (interior_subset h)⟩
    have hh := h.smooth.continuous.abs.tendsto x
    rw [ht,abs_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds (half_pos (rate_pos n)))] with y hy
    exact indicator_apply_eq_zero.mpr fun _ => trim_left (rate_pos n) hy
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
  exact indicator_of_notMem (fun h => hy (subset_closure h)) _

lemma smooth_cut (n : ℕ) : ContDiff ℝ 1 (cut S f n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ S
  · exact (((trim_smooth (rate n)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp h.smooth).contDiffAt.congr_of_eventuallyEq
      (h.inside hx n)
  exact contDiff_const.contDiffAt.congr_of_eventuallyEq (h.outside hx n)

lemma derivative (n : ℕ) (e x : Pt) :
    dir e (cut S f n) x = S.indicator (fun y => deriv (trim (rate n)) (f y)*dir e f y) x := by
  by_cases hx : x ∈ S
  · have hd := ((trim_smooth (rate n)).differentiable (by simp) (f x)).hasDerivAt.comp_hasFDerivAt x
      ((h.smooth.differentiable one_ne_zero x).hasFDerivAt)
    simp only [dir,(h.inside hx n).fderiv_eq,hd.fderiv,indicator_of_mem hx,
      smul_apply,smul_eq_mul]
  simp [dir,(h.outside hx n).fderiv_eq,hx]

lemma limits (e x : Pt) :
    (∀ᶠ n in atTop, cut S f n x = S.indicator f x) ∧
      (∀ᶠ n in atTop, dir e (cut S f n) x = S.indicator (dir e f) x) := by
  by_cases hx : x ∈ S
  · have ht := rate_lim.eventually (gt_mem_nhds (abs_pos.mpr (h.interior x hx)))
    constructor
    · filter_upwards [ht] with n hn
      simp only [cut,indicator_of_mem hx,Function.comp_apply,(trim_right (rate_pos n) hn).1]
    filter_upwards [ht] with n hn
    simp only [h.derivative,indicator_of_mem hx,(trim_right (rate_pos n) hn).2,one_mul]
  exact ⟨Eventually.of_forall fun n => by simp [cut,hx],
    Eventually.of_forall fun n => by simp [h.derivative,hx]⟩

lemma estimates (e : Pt) : ∃ C, ∀ n x, |cut S f n x| ≤ C*|f x| ∧
    |dir e (cut S f n) x| ≤ C*|dir e f x| := by
  obtain ⟨C,hC⟩ := trim_bound
  have hc := (abs_nonneg _).trans (hC 0 0).2
  refine ⟨C,fun n x => ?_⟩
  by_cases hx : x ∈ S
  · refine ⟨by simpa only [cut,indicator_of_mem hx,Function.comp_apply] using (hC n (f x)).1,?_⟩
    rw [h.derivative,indicator_of_mem hx,abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _).2 (abs_nonneg _)
  rw [h.derivative,indicator_of_notMem hx,show cut S f n x = 0 from indicator_of_notMem hx _,abs_zero]
  exact ⟨by positivity,by positivity⟩

end Side
end Tangential.Nodal

