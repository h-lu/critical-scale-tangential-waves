module
public import Proofs.Automatic.Picone

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {w P φ : Field} {r : ℝ} {x : Pt}

lemma product_dir {u v : Line} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hv : DifferentiableAt ℝ v t) :
    deriv (u*v) t ^ 2 = deriv v t * deriv (u*u*v) t + v t^2 * deriv u t^2 := by
  rw [deriv_mul hu hv,deriv_mul (hu.mul hu) hv,deriv_mul hu hu,Pi.mul_apply]
  ring

lemma product_energy (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) :
    gradSq (φ*w) x = (dx w x * dx (φ*φ*w) x + dy w x * dy (φ*φ*w) x) +
      w x^2 * gradSq φ x := by
  have hx := differentiableAt_id.prodMk (differentiableAt_const (𝕜:=ℝ) (x:=x.1) x.2)
  have hy := (differentiableAt_const (𝕜:=ℝ) (x:=x.2) x.1).prodMk differentiableAt_id
  have he : dx (φ*w) x ^ 2 = dx w x * dx (φ*φ*w) x + w x^2 * dx φ x^2 :=
    product_dir (hφ.comp x.1 hx) (hw.comp x.1 hx)
  have ht : dy (φ*w) x ^ 2 = dy w x * dy (φ*φ*w) x + w x^2 * dy φ x^2 :=
    product_dir (hφ.comp x.2 hy) (hw.comp x.2 hy)
  rw [gradSq,he,ht,gradSq]
  ring

lemma grad_cont (hφ : ContDiff ℝ ∞ φ) : Continuous (gradSq φ) :=
  ((dx_smooth hφ).continuous.pow 2).add ((dy_smooth hφ).continuous.pow 2)

lemma grad_nonneg (φ : Field) (x : Pt) : 0 ≤ gradSq φ x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

namespace State
variable (s : State S r P w)
include s

lemma variation (hφ : ContDiff ℝ ∞ φ) :
    form S (r^2) (fun x => P x-2*w x) (jet (φ*w)) =
      r^2 * (∫ x in S, w x^2 * gradSq φ x) - ∫ x in S, w x^3 * φ x^2 := by
  have hf : ContDiffOn ℝ ∞ (φ*φ*w) (closure S) := (hφ.contDiffOn.mul hφ.contDiffOn).mul s.smooth
  have hc := s.continuous
  have hq : ContinuousOn φ (closure S) := hφ.continuous.continuousOn
  have he := cross_int s.dom s.smooth hf r
  have hu : IntegrableOn (fun x => r^2*(w x^2 * gradSq φ x)) S :=
    (s.dom.integrable_cont ((hc.pow 2).mul (grad_cont hφ).continuousOn)).const_mul _
  have hv : IntegrableOn (fun x => w x^3 * φ x^2) S :=
    s.dom.integrable_cont ((hc.pow 3).mul (hq.pow 2))
  have hw : IntegrableOn (fun x => (w x-P x)*w x*(φ*φ*w) x) S := s.dom.integrable_cont (((hc.sub s.potential).mul hc).mul hf.continuousOn)
  rw [← integral_const_mul,← integral_sub hu hv,← sub_zero (∫ x in S, _ - _),
    ← sub_self (∫ x in S, (w x-P x)*w x*(φ*φ*w) x)]
  nth_rw 2 [← s.test hf]
  erw [← integral_sub hw he,← integral_sub (hu.sub hv) (hw.sub he)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.dom.opened.measurableSet] with x hx
  change r^2 * gradSq (φ*w) x + (P x-2*w x)*(φ*w) x^2 = _
  rw [product_energy (hφ.differentiable (by simp) _) ((s.reg hx).differentiableAt (by simp))]
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

end State

end Tangential.Wall.Automatic
