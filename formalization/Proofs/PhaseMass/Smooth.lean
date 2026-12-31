module
public import Proofs.PhaseMass.Uniform

/-! Strong smoothness in the mass space, with the pointwise derivative formula. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMass
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseDecay
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E × ℝ → Line} {p q v : E} {a t s T : ℝ}

namespace Bundle
variable [FiniteDimensional ℝ E] (h : Bundle U T f)
include h

lemma param (v : E) : Bundle U T (d v f) := h.diff (v,0)

def linear (hp : p ∈ U) : E →ₗ[ℝ] D T where
  toFun v := input T (d v f) p
  map_add' v w := by
    apply Subtype.ext
    change (input T (d (v+w) f) p).val =
      (input T (d v f) p).val + (input T (d w f) p).val
    simp only [(h.param _).val hp]
    funext z
    simp only [Pi.add_apply,field,d,step]
    rw [show (v+w,(0:ℝ)) = (v,0)+(w,0) by simp,map_add]
  map_smul' a v := by
    apply Subtype.ext
    change (input T (d (a • v) f) p).val = a • (input T (d v f) p).val
    simp only [(h.param _).val hp]
    funext z
    simp only [Pi.smul_apply,field,d,step]
    rw [show (a • v,(0:ℝ)) = a • (v,0) by simp,map_smul]

def derivative (hp : p ∈ U) : E →L[ℝ] H T :=
  (D.embed.comp (h.linear hp)).toContinuousLinearMap

lemma derivative_apply (hp : p ∈ U) (v : E) :
    h.derivative hp v = mass T (d v f) p := rfl

lemma hasFDeriv (hp : p ∈ U) : HasFDerivAt (mass T f) (h.derivative hp) p := by
  obtain ⟨B,hB,hb⟩ := h.pointwise hp
  let N := massNorm (some T) (fun z => exp (-1*|z.1|))
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, B*N*‖q-p‖ ≤ ε :=
    (show ContinuousAt (fun q => B*N*‖q-p‖) p by fun_prop).eventually
      (ge_mem_nhds (by simpa using hε))
  filter_upwards [hb,he,h.opened.mem_nhds hp] with q hq ht hq'
  rw [h.derivative_apply,mass,mass,mass,← map_sub,← map_sub,D.norm]
  let r := input T f q - input T f p - input T (d (q-p) f) p
  refine (massNorm_mono (weight T) r.good.l2 (show 0 ≤ B*‖q-p‖^2 by positivity) ?_).trans ?_
  swap
  · change B * ‖q-p‖^2 * N ≤ ε * ‖q-p‖
    rw [show B*‖q-p‖^2*N = B*N*‖q-p‖*‖q-p‖ by ring]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  filter_upwards [ae_restrict_mem (region_meas (some T))] with z hz
  have hv := hq z hz
  rw [← h.val hq',← h.val hp,← (h.param _).val hp] at hv
  exact hv

lemma fderiv_apply (hp : p ∈ U) (v : E) :
    fderiv ℝ (mass T f) p v = mass T (d v f) p := by
  rw [(h.hasFDeriv hp).fderiv,h.derivative_apply hp]

theorem smooth_mass : ContDiffOn ℝ ∞ (mass T f) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hp => (h.hasFDeriv hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen h.opened,contDiffOn_clm_apply]
    exact ⟨fun _ hp => (h.hasFDeriv hp).differentiableAt.differentiableWithinAt,
      by simp,fun v => (ih (h.param v)).congr fun _ hp => h.fderiv_apply hp v⟩

end Bundle

end Tangential.PhaseMass
