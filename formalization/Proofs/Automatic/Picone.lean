module
public import Proofs.Automatic.Equation

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {f w P φ : Field} {r : ℝ} {x : Pt}

lemma cross_int (d : Domain S) (hw : ContDiffOn ℝ ∞ w (closure S))
    (hf : ContDiffOn ℝ ∞ f (closure S)) (r : ℝ) :
    IntegrableOn (fun x => r^2*(dx w x * dx f x + dy w x * dy f x)) S := by
  have h₁ := smooth_form d hw
  have h₂ := smooth_form d hf
  exact ((h₁.2.2.1.integrable_mul h₂.2.2.1).add
    (h₁.2.2.2.integrable_mul h₂.2.2.2)).const_mul _

lemma grad_int (d : Domain S) (hf : ContDiffOn ℝ ∞ f (closure S)) :
    IntegrableOn (gradSq f) S := by
  have h₁ := smooth_form d hf
  exact h₁.2.2.1.integrable_sq.add h₁.2.2.2.integrable_sq

lemma picone_real (a b da db : ℝ) (hb : 0 < b) :
    db * ((da*a+a*da)*b - a*a*db)/b^2 ≤ da^2 := by
  rw [div_le_iff₀ (sq_pos_of_pos hb)]
  linarith only [sq_nonneg (a*db-b*da)]

lemma picone_dir {u v : Line} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hv : DifferentiableAt ℝ v t) (hp : 0 < v t) :
    deriv v t * deriv (fun s => u s*u s/v s) t ≤ deriv u t^2 := by
  erw [((hu.hasDerivAt.mul hu.hasDerivAt).div hv.hasDerivAt hp.ne').deriv,← mul_div_assoc]
  exact picone_real _ _ _ _ hp

lemma picone_point (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) (hp : 0 < w x) :
    dx w x * dx (φ*φ/w) x + dy w x * dy (φ*φ/w) x ≤ gradSq φ x := by
  have hx := differentiableAt_id.prodMk (differentiableAt_const (𝕜:=ℝ) (x:=x.1) x.2)
  have hy := (differentiableAt_const (𝕜:=ℝ) (x:=x.2) x.1).prodMk differentiableAt_id
  exact add_le_add (picone_dir (hφ.comp x.1 hx) (hw.comp x.1 hx) hp)
    (picone_dir (hφ.comp x.2 hy) (hw.comp x.2 hy) hp)

lemma State.picone (s : State S r P w) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in S, (w x-P x)*φ x^2) ≤ r^2 * ∫ x in S, gradSq φ x := by
  have hf := (hφ.contDiffOn.mul hφ.contDiffOn).div s.smooth (fun _ h => (s.pos _ h).ne')
  have hi := cross_int s.dom s.smooth hf r
  have he := setIntegral_mono_on hi ((grad_int s.dom hφ.contDiffOn).const_mul (r^2))
    s.dom.opened.measurableSet (fun x hx => mul_le_mul_of_nonneg_left (picone_point
      (hφ.differentiable (by simp) x) ((s.reg hx).differentiableAt (by simp))
        (s.pos _ (subset_closure hx))) (sq_nonneg _))
  erw [s.test hf,integral_const_mul] at he
  refine le_trans (le_of_eq ?_) he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem s.dom.opened.measurableSet] with x hx
  have hw := s.pos x (subset_closure hx)
  simp only [Pi.div_apply]
  field_simp

end Tangential.Wall.Automatic
