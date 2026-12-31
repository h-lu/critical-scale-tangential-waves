module
public import Proofs.PhaseSection.Frequency

/-! Recover a function from its mean and its angular derivative by integration along the circle. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

def turn (f : Point → ℝ) (p : Point) := fderiv ℝ f p (vector p)
def kernel (r : ℝ) := r * tau⁻¹ - 1

lemma continuous_kernel : Continuous kernel := by unfold kernel; fun_prop

variable {b : Point → ℝ}

lemma smooth_turn (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (turn b) U :=
  (hb.fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply
    (fun p _ => (vector_smooth p).contDiffWithinAt)

lemma recover (ho : IsOpen U) (hs : Stable U) (hb : ContDiffOn ℝ ∞ b U) (hp : p ∈ U) :
    rotationAverage b p + avg tau sweepL kernel (turn b) p = b p := by
  let f (r : ℝ) := tau⁻¹ * b (sweep p r)
  let g (r : ℝ) := kernel r * turn b (sweep p r)
  have hd (r : ℝ) : HasDerivAt (fun x => kernel x * b (sweep p x)) (f r + g r) r := by
    have hk : HasDerivAt kernel tau⁻¹ r := by
      simpa only [one_mul] using! ((hasDerivAt_id' r).mul_const tau⁻¹).sub_const 1
    exact hk.fun_mul (((hb.contDiffAt (ho.mem_nhds (hs _ hp r))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt _ (sweep_deriv p r))
  have hc : Continuous (sweep p) := continuous_iff_continuousAt.mpr fun r =>
    (sweep_deriv p r).continuousAt
  have hf : Continuous f := continuous_const.mul
    (hb.continuousOn.comp_continuous hc (fun r => hs _ hp r))
  have hg : Continuous g := continuous_kernel.mul
    ((smooth_turn ho hb).continuousOn.comp_continuous hc (fun r => hs _ hp r))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=tau)
    (fun r _ => hd r) ((hf.add hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le tau_pos.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_add (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self),kernel,mul_inv_cancel₀ tau_pos.ne',
    sub_self,zero_mul,kernel,zero_mul,zero_sub,zero_sub,sweep_zero,neg_one_mul,neg_neg] at he
  exact he

end Tangential.PhaseSection
