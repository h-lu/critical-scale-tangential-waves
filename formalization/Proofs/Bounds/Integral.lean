module
public import Proofs.Bounds.Box

/-! Uniform local squared mass from the equation, independent of the supremum. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff Topology
variable {V : Line} {f : Field}

lemma IsUpper.bound (hV : IsUpper V) {s r : ℝ} (hs : |s| ≤ r) : V s ≤ V r := by
  rw [← hV.abs_eq s]
  exact hV.mono.monotoneOn (abs_nonneg s) ((abs_nonneg _).trans hs) hs

namespace Box

lemma local_ineq (hV : IsUpper V) (hf : PositiveCell V f) {x : Pt} (hx : x ∈ rect 1) :
    weight x * (f x)^2 ≤ (2*V 1+18)^2 + 2*(curv x*f x - weight x*lap f x) := by
  have h1 := hV.bound (mem_seg.mp hx.1)
  have h2 := weight_pos x
  have h3 := (hf.2.2 x).le
  have h4 := mul_le_mul_of_nonneg_right (curv_lower x) h3
  have h5 := mul_le_mul_of_nonneg_right h1 (mul_nonneg h2 h3)
  have h6 := mul_nonneg h2 (sq_nonneg (f x-(2*V 1+18)))
  have h7 := mul_le_mul_of_nonneg_right (weight_le hx) (sq_nonneg (2*V 1+18))
  have h8 := congrArg (fun y => weight x*y) (hf.1.2 x)
  linarith only [h4,h5,h6,h7,h8]

lemma int_sq (hf : Continuous f) (r : ℝ) :
    IntegrableOn (fun x => weight x * (f x)^2) (rect r) :=
  integrable (product cont_weight (hf.pow 2)) r

lemma local_bound (hV : IsUpper V) (hf : PositiveCell V f) :
    ∫ x in rect 1, weight x * (f x)^2 ≤ 4*(2*V 1+18)^2 := by
  have hi := int_sq hf.1.1.continuous 1
  have hg := integrable (product cont_curv hf.1.1.continuous) 1
  have hh := integrable (product cont_weight (cont_lap hf.1.1)) 1
  have hgh : IntegrableOn (fun x => curv x*f x - weight x*lap f x) (rect 1) :=
    hg.sub hh
  have hk : IntegrableOn (fun _ => (2*V 1+18)^2) (rect 1) := integrable continuous_const 1
  refine (setIntegral_mono_on hi (g := fun x =>
    (2*V 1+18)^2 + 2*(curv x*f x - weight x*lap f x)) (hk.add (hgh.const_mul 2))
    (measurable 1) (fun _ hx => local_ineq hV hf hx)).trans_eq ?_
  rw [integral_add hk (hgh.const_mul 2),const (by norm_num : (0:ℝ) ≤ 1),
    integral_const_mul,integral_sub hg hh,ibp hf.1.1]
  ring

lemma peak_cost (hf : Continuous f) {r M : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2)
    (hM : 0 < M) (h : ∀ x ∈ rect r, M/4 ≤ f x) :
    (2*r)^2*(M^2/256) ≤ ∫ x in rect 1, weight x * (f x)^2 := by
  have hsub : rect r ⊆ rect 1 := by
    have hs : seg r ⊆ seg 1 := Icc_subset_Icc (by linarith) (by linarith)
    exact prod_mono hs hs
  have hi := int_sq hf 1
  have h0 : 0 ≤ᵐ[volume.restrict (rect 1)] (fun x => weight x*(f x)^2) :=
    Eventually.of_forall fun x => mul_nonneg (weight_pos _) (sq_nonneg _)
  rw [← const hr.le]
  refine le_trans (setIntegral_mono_on (integrable continuous_const r)
    (hi.mono_set hsub) (measurable r) ?_) (setIntegral_mono_set hi h0
      (Eventually.of_forall fun _ => @hsub _))
  intro x hx
  have h1 := q_low ((mem_seg.mp hx.1).trans hr')
  have h2 := q_low ((mem_seg.mp hx.2).trans hr')
  have h3 := pow_le_pow_left₀ (show 0 ≤ M/4 by positivity) (h x hx) 2
  calc
    _ = 1/4*(1/4)*(M/4)^2 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul h1 h2 (by norm_num) (q_pos _)) h3 (sq_nonneg _) (weight_pos _)

end Box
end Tangential

