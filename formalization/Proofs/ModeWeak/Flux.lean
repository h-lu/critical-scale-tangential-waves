module
public import Proofs.ModeWeak.Compact

/-! Test the divergence of the normalized mode using its smooth window on the plane. -/
@[expose] public noncomputable section
namespace Tangential.ModeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeChart ModeWindow ModeCompact ModeScale ModeIntegral ModeAxis
open Wall.Blowup Deformation

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

variable {R₀ : Solutions}
variable {φ ψ : Field} {L : ℝ} {b : ModePeak.Bounds L}

def flux (r f : Field) := r*r*dx f
def divergence (r f : Field) := dx (flux r f) + dy (dy f)

lemma smooth_flux (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flux r f) := (hr.mul hr).mul (dx_smooth hf)

lemma smooth_div (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (divergence r f) :=
  (dx_smooth (smooth_flux hr hf)).add (dy_smooth (dy_smooth hf))

lemma identity (hg : g.Admissible) (hf : ContDiff ℝ ∞ f) (V : Field)
    (ρ h y : ℝ) (p : Pt) :
    divergence (metric g ρ h y) f p =
    metric g ρ h y p * dx (metric g ρ h y) p * dx f p + ModeScale.drift g ρ h y p * dy f p +
    metric g ρ h y p ^ 2 * ModeScale.potential g ρ h y V p * f p -
    operator g ρ h y V f p := by
  have hm := (metric_smooth hg ρ h y).differentiable (by simp)
  rw [divergence,flux,dx_mul (hm.mul hm) (diff_dx (c2 hf)),dx_mul hm hm]
  simp only [Pi.add_apply,Pi.mul_apply,operator]
  ring

lemma parts (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f)
    (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ p, divergence r f p * φ p) = -(∫ p, flux r f p * dx φ p) - (∫ p, dy f p * dy φ p) := by
  have hx := smooth_flux hr hf
  have hy := dy_smooth hf
  have i := int_product_test (dx_smooth hx).continuous hp.continuous hk
  have j := int_product_test (dy_smooth hy).continuous hp.continuous hk
  simp only [divergence,Pi.add_apply,add_mul]
  rw [integral_add i j]
  simp only [dx_eq (hx.differentiable (by simp) _),dy_eq (hy.differentiable (by simp) _),
    dx_eq (hp.differentiable (by simp) _),dy_eq (hp.differentiable (by simp) _),
    classical_ibp (hx.of_le (by simp)) hp hk,classical_ibp (hy.of_le (by simp)) hp hk,
    sub_eq_add_neg]

lemma weak (hF : ∀ n, ContDiff ℝ ∞ (F n)) (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hm : Follows G (fun _ => 1)) (hf : First F f) (hr : Follows
      (fun n => divergence (G n) (F n)) r) (hp : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ p, r p * φ p) = -(∫ p, dx f p * dx φ p) - (∫ p, dy f p * dy φ p) := by
  have he : Follows (fun n => flux (G n) (F n)) (dx f) := by
    intro p X hx
    have hi := hm p X hx
    simpa only [one_mul] using! (hi.mul hi).mul (hf.normal p X hx)
  have hv : ContDiff ℝ 1 φ := hp.of_le (by simp)
  have hl := against hr (fun n => (smooth_div (hG n) (hF n)).continuous) hp.continuous hk
  have hx := against he (fun n => (smooth_flux (hG n) (hF n)).continuous)
    (dx_smooth hp).continuous (Trace.compact_x hv hk)
  have hy := against hf.tangent (fun n => (dy_smooth (hF n)).continuous)
    (dy_smooth hp).continuous (Trace.compact_y hv hk)
  exact tendsto_nhds_unique (hl.congr (fun n => parts (hG n) (hF n) hp hk)) (hx.neg.sub hy)

end Tangential.ModeWeak
