module
public import Proofs.Resolvent.Limit

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {x : ℕ → graph S}

lemma inverse_sq (f : H S) :
    ‖inverse S f‖^2 ≤ ‖f‖ * ‖J S (inverse S f)‖ := by
  rw [← real_inner_self_eq_norm_sq,inverse_pair]
  exact real_inner_le_norm _ _

lemma mass_sq (v : graph S) : ‖J S v‖^2 ≤ ‖inverse S (J S v)‖ * ‖v‖ := by
  rw [← real_inner_self_eq_norm_sq,← inverse_pair]
  exact real_inner_le_norm _ _

lemma Domain.strong_limit (h : Domain S) (hx : ∀ i, ‖x i‖ ≤ 2)
    (ht : ∀ L : graph S →L[ℝ] ℝ, Tendsto (fun i => L (x i)) atTop (𝓝 0)) :
    Tendsto (fun i => ‖J S (x i)‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun i => ‖inverse S (J S (x i))‖) atTop (𝓝 0) := by
    apply norm_from_sq (fun _ => norm_nonneg _)
    refine squeeze_zero (fun _ => sq_nonneg _) (fun i => (inverse_sq _).trans
      (mul_le_mul_of_nonneg_right ((J_le (x i)).trans (hx i)) (norm_nonneg _))) ?_
    simpa only [mul_zero] using (h.double_limit hx ht).const_mul 2
  apply norm_from_sq (fun _ => norm_nonneg _)
  refine squeeze_zero (fun _ => sq_nonneg _) (fun i => (mass_sq _).trans
    (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _))) ?_
  simpa only [zero_mul] using hi.mul_const 2

theorem Domain.compact_mass (h : Domain S) : IsCompactOperator (J S) := by
  let : TopologicalSpace.SeparableSpace (graph S) := separable S
  apply (isCompactOperator_iff_image_closedBall_subset_compact (J S).toLinearMap
    (zero_lt_one : (0:ℝ) < 1)).mpr
  refine ⟨_,IsSeqCompact.isCompact ?_,Subset.rfl⟩
  intro u hu
  choose x hx he using hu
  have hb (n : ℕ) : ‖x n‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx n
  obtain ⟨y,hy,σ,hσ,ht⟩ := weak_subseq hb
  refine ⟨J S y,⟨y,by simpa only [Metric.mem_closedBall,dist_zero_right] using hy,rfl⟩,σ,hσ,?_⟩
  have hv : u = J S ∘ x := funext fun i => (he i).symm
  rw [hv,tendsto_iff_norm_sub_tendsto_zero]
  simp only [Function.comp_apply,← map_sub]
  apply h.strong_limit (x:=fun i => x (σ i) - y)
  · exact fun i => (norm_sub_le _ _).trans (by linarith [hb (σ i)])
  intro L
  simpa only [map_sub,sub_self] using (ht L).sub_const (L y)

end Tangential.Wall
