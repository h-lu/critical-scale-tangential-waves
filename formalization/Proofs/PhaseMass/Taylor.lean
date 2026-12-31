module
public import Proofs.PhaseMass.Core

/-! A uniform second order bound on a convex parameter slice. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMass
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseDecay
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E × ℝ → Line} {p q v : E} {a t s T : ℝ}

lemma quadratic {F : E → ℝ} {C : ℝ} (hU : Convex ℝ U)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F x)
    (hC : 0 ≤ C) (hb : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 F x‖ ≤ C)
    (hp : p ∈ U) (hq : q ∈ U) :
    ‖F q - F p - fderiv ℝ F p (q-p)‖ ≤ C * ‖q-p‖^2 := by
  rw [sq,← mul_assoc]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (s:=U ∩ Metric.closedBall p ‖q-p‖) (f:=F)
    (fun x hx => (hs x hx.1).differentiableAt (by simp)) ?_
    (hU.inter (convex_closedBall p ‖q-p‖))
    ⟨hp,Metric.mem_closedBall_self (norm_nonneg _)⟩ ⟨hq,by simp [dist_eq_norm]⟩
  intro x hx
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show ‖x-p‖ ≤ ‖q-p‖ by simpa [dist_eq_norm] using hx.2) hC)
  refine hU.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z hz => ((hs z hz).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
    ?_ hp hx.1
  intro z hz
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact hb z hz

lemma weight (T : ℝ) : L2Cell (some T) (fun z => exp (-1*|z.1|)) := by
  have hi : MemLp (fun s : ℝ => exp (-1*|s|)) 2 := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    simpa only [← Real.exp_nat_mul,Nat.cast_ofNat,← mul_assoc,
      show (2:ℝ)*(-1) = -2 by ring] using (exp_abs_int (b:=2) (by norm_num))
  have hq : MemLp (fun _ => (1:ℝ)) 2 (volume.restrict (Ioo 0 T)) := memLp_const _
  have he : volume.restrict (region (some T)) = (volume : Measure ℝ).prod
      (volume.restrict (Ioo 0 T)) := measure_region _
  rw [L2Cell,he]
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable.comp_fst).mpr
    (by simpa only [one_pow,mul_one] using hi.integrable_sq.mul_prod hq.integrable_sq)

end Tangential.PhaseMass
