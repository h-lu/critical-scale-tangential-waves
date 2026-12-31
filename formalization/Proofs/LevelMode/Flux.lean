module
public import Proofs.LevelMode.Uniform

/-! Integration by parts for compact C¹ tests, including products with the limiting field. -/
@[expose] public noncomputable section
namespace Tangential.LevelMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelAxis
open TubeWeak TubeSource ModeDecay ModePeak
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a B K d C L : ℝ} {R f u : Field} {v : Jet}
  {A : ℝ → Field} {H E : Steps} {U F R₀ : Solutions}

open ModeAxis ModeCompact ModeScale ModeWindow ModeIntegral Wall.Blowup
variable {r V W φ G₀ : Field} {ρ y s : ℝ} {Y Z : Steps} {Q : ℕ → Pt} {G : Solutions}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds 1} {N : ℕ → ℕ}

open ModeWeak

lemma ibp_one {g : Field} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (h : HasCompactSupport g)
    (v : Pt) :
    (∫ x, fderiv ℝ f x v * g x) = -(∫ x, f x * fderiv ℝ g x v) := by
  have h1 : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h3 : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (h.fderiv ℝ).comp_left (g := fun L : Pt →L[ℝ] ℝ => L v) rfl
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (int_product_test h1 hg.continuous h) (int_product_test hf.continuous h2 h3)
    (int_product_test hf.continuous hg.continuous h)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable (by simp) x),neg_neg]

lemma parts_one (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (hp : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    (∫ p, divergence r f p * φ p) = -(∫ p, flux r f p * dx φ p) - (∫ p, dy f p * dy φ p) := by
  have hx := smooth_flux hr hf
  have hy := dy_smooth hf
  have i := int_product_test (dx_smooth hx).continuous hp.continuous hk
  have j := int_product_test (dy_smooth hy).continuous hp.continuous hk
  simp only [divergence,Pi.add_apply,add_mul]
  rw [integral_add i j]
  simp only [dx_eq (hx.differentiable (by simp) _),dy_eq (hy.differentiable (by simp) _),
    dx_eq (hp.differentiable one_ne_zero _),dy_eq (hp.differentiable one_ne_zero _),
    ibp_one (hx.of_le (by simp)) hp hk,ibp_one (hy.of_le (by simp)) hp hk,
    sub_eq_add_neg]

lemma weak_one (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hm : Follows G (fun _ => 1)) (hf : First F f) (hr : Follows
      (fun n => divergence (G n) (F n)) r) (hp : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    (∫ p, r p * φ p) = -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p) := by
  have he : Follows (fun n => flux (G n) (F n)) (dx f) := by
    intro p X hx
    have hi := hm p X hx
    simpa only [one_mul] using! (hi.mul hi).mul (hf.normal p X hx)
  have hv : ContDiff ℝ 1 φ := hp
  have hl := against hr (fun n => (smooth_div (hG n) (hF n)).continuous) hp.continuous hk
  have hx := against he (fun n => (smooth_flux (hG n) (hF n)).continuous)
    (contDiff_dx hp (m:=0) (by simp)).continuous (Trace.compact_x hv hk)
  have hy := against hf.tangent (fun n => (dy_smooth (hF n)).continuous)
    (contDiff_dy hp (m:=0) (by simp)).continuous (Trace.compact_y hv hk)
  exact tendsto_nhds_unique (hl.congr (fun n => parts_one (hG n) (hF n) hp hk)) (hx.neg.sub hy)

end Tangential.LevelMode
