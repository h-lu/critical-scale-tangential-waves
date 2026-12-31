module
public import Proofs.Crest.Flux

/-! The Gaussian bound on the central logarithmic rate, without a spectral minimizer. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Mixture
namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma major_int {w : ℝ} (hw : 0 < w) :
    Integrable (major f k w) ∧ ∫ s, major f k w s =
      beta w + 2*f 0*(1 - 1/√(1+rate f 0/w)) - rate k 0 := by
  have hh : Integrable (fun s => rho w s * gaussian (rate f 0) s) :=
    ((rho_decay hw).prod (gaussian_decay (h.fp_rate 0))).slice 0
  have h₁ := (rho_int hw).const_mul (beta w + 2*f 0 - rate k 0)
  have h₂ := hh.const_mul (2*f 0)
  refine ⟨h₁.sub h₂,?_⟩
  unfold major
  rw [integral_sub h₁ h₂,integral_const_mul,integral_const_mul,rho_total hw,
    rho_gaussian hw (h.fp_rate 0).le]
  ring

lemma change_int {w : ℝ} (hw : 0 < w) : Integrable (change k w) := by
  have hb := (NormalBound.const (beta w - rate k 0)).sub
    ((NormalBound.const (w*beta w)).mul (NormalBound.fst.pow 2))
  have hi : Integrable (fun s => rho w s*(beta w - rate k 0 - w*beta w*s^2)) :=
    ((rho_decay hw).mul hb).slice 0
  exact integrable_of_le_of_le (h.change_cont w).aestronglyMeasurable
    (Eventually.of_forall (h.change_lower hw)) (Eventually.of_forall (h.change_le hw))
    hi (h.major_int hw).1

theorem rayleigh {w : ℝ} (hw : 0 < w) :
    rate k 0 ≤ beta w + 2*f 0*(1 - 1/√(1+rate f 0/w)) := by
  have hb := integral_mono (h.change_int hw) (h.major_int hw).1 (h.change_le hw)
  rw [integral_eq_zero_of_hasDerivAt_of_integrable (h.current_D w) (h.change_int hw)
    (h.current_int hw),(h.major_int hw).2] at hb
  exact sub_nonneg.mp hb

end Law
end Tangential.Crest
