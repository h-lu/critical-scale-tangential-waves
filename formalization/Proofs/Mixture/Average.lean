module
public import Proofs.Mixture.Flux

/-! Integration of the normalized equation against the chosen Gaussian. -/
public noncomputable section
namespace Tangential.Mixture
open Set MeasureTheory
open scoped ContDiff
variable {w : Field} {c : Cells} (hw : c.NormalizedDeficit w) (hc : c.Lines)
include hw hc

omit hc in
lemma signs (z : ℝ) : 0 ≤ avg b₀ w z :=
  integral_nonneg fun s => mul_nonneg (rho_pos b_pos s).le (hw.nonneg (s,z))

lemma derivatives (z : ℝ) :
    HasDerivAt (avg b₀ w) (avg b₀ (dy w) z) z ∧
    HasDerivAt (avg b₀ (dy w)) (avg b₀ (dy (dy w)) z) z := by
  have ha := hw.axial hc
  have hh := hw.higher hc 2
  have h := (NormalDecay.of_higher hh).bound
  have hy := (NormalDecay.of_higher hh.2.2).bound
  have hyy := (NormalDecay.of_higher hh.2.2.2.2).bound
  exact ⟨avg_deriv b_pos h hy ha.diff _,avg_deriv b_pos hy hyy ha.dy.diff _⟩

lemma inequality (z : ℝ) :
    avg b₀ (dy (dy w)) z ≤ B₀ * avg b₀ w z - avg b₀ w z^2 + C₀ := by
  let y := avg b₀ w z
  obtain ⟨he,hi⟩ := flux_integral hw hc y z
  have hh := hw.higher hc 2
  have h0 : Integrable (fun s => rho b₀ s*w (s,z)) :=
    ((rho_decay b_pos).mul (NormalDecay.of_higher hh).bound).slice z
  have h2 : Integrable (fun s => rho b₀ s*dy (dy w) (s,z)) :=
    ((rho_decay b_pos).mul (NormalDecay.of_higher hh.2.2.2.2).bound).slice z
  have h1 := h0.const_mul (B₀-2*y)
  have h3 := (rho_int b_pos).const_mul (y^2+C₀)
  have ht := integral_mono h2 ((h1.add h3).add hi) (fun s => by
    simp only [Pi.add_apply]
    convert mul_le_mul_of_nonneg_left (square hw hc y (s,z)) (rho_pos b_pos s).le using 1
    ring)
  rw [integral_add' (h1.add h3) hi,integral_add' h1 h3,integral_const_mul,
    integral_const_mul,rho_total b_pos,he] at ht
  change avg b₀ (dy (dy w)) z ≤ (B₀-2*y)*y + (y^2+C₀)*1 + 0 at ht
  change _ ≤ B₀*y-y^2+C₀
  linarith only [ht]

end Tangential.Mixture

