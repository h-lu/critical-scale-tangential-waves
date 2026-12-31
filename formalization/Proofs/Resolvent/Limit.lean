module
public import Proofs.Resolvent.Weak

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {x : ℕ → graph S}

lemma norm_from_sq {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ht : Tendsto (fun i => a i ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (ha _),Real.sqrt_zero] using ht.sqrt

lemma Domain.double_limit (h : Domain S) (hx : ∀ i, ‖x i‖ ≤ 2)
    (ht : ∀ L : graph S →L[ℝ] ℝ, Tendsto (fun i => L (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => ‖J S (inverse S (J S (x i)))‖) atTop (𝓝 0) := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp h.compact
  let : IsFiniteMeasure (μ S) := h.finite
  let A := h.reader.comp (J S)
  let f : ℕ → Field := fun i => extend (A (x i))
  apply norm_from_sq (fun _ => norm_nonneg _)
  have he (i : ℕ) : ‖J S (inverse S (J S (x i)))‖^2 = ∫ p in S, (f i p)^2 :=
    sq_eq (h.reader_ae (J S (x i)))
  simp_rw [he]
  have hh := tendsto_integral_of_dominated_convergence (μ:=μ S)
    (F:=fun i p => (f i p)^2) (f:=fun _ => 0) (fun _ => (‖A‖ * 2)^2)
    (fun i => ((h.mass (extend_cont (A (x i)))).aestronglyMeasurable.pow 2))
    (integrable_const _) (fun i => ?_) ?_
  · simpa only [integral_zero] using hh
  · filter_upwards [ae_restrict_mem h.opened.measurableSet] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb : ‖f i p‖ ≤ ‖A‖ * 2 := by
      unfold f
      rw [extend_apply _ (subset_closure hp)]
      exact ((A (x i)).norm_coe_le_norm _).trans ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg A)))
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  filter_upwards [ae_restrict_mem h.opened.measurableSet] with p hp
  have ht' := ht ((ContinuousMap.evalCLM ℝ ⟨p,subset_closure hp⟩).comp A)
  have hv : Tendsto (fun i => f i p) atTop (𝓝 0) := by
    simp only [f,extend_apply _ (subset_closure hp)]
    exact ht'
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hv.pow 2

end Tangential.Wall
