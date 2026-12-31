module
public import Proofs.Normal.Regular

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {O K : Set E} {φ f : E → ℝ}

structure Cut (O : Set E) (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ O

lemma cut_exists (hO : IsOpen O) (hK : IsCompact K) (h : K ⊆ O) :
    ∃ φ : E → ℝ, Cut O φ ∧ ∀ p ∈ K, ∀ᶠ x in 𝓝 p, φ x = 1 := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:E)
  obtain ⟨V,hv,h1,h2⟩ := hK.exists_isOpen_closure_subset
    ((hO.inter Metric.isOpen_ball).mem_nhdsSet.mpr (subset_inter h hR))
  obtain ⟨U,hu,h3,h4⟩ := hK.exists_isOpen_closure_subset (hv.mem_nhdsSet.mpr h1)
  obtain ⟨φ,hφ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    hv isClosed_closure h4
  have ht : tsupport φ = closure V := congrArg closure hs
  refine ⟨φ,⟨hφ,?_,by rw [ht]; exact h2.trans inter_subset_left⟩,fun p hp => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R)
      (by rw [hs]; exact subset_closure.trans (h2.trans
        (inter_subset_right.trans Metric.ball_subset_closedBall)))
  filter_upwards [hu.mem_nhds (h3 hp)] with x hx using (he _).mp (subset_closure hx)

lemma cut_at {p : E} (hO : O ∈ 𝓝 p) : ∃ φ : E → ℝ, Cut O φ ∧ ∀ᶠ x in 𝓝 p, φ x = 1 := by
  obtain ⟨U,hs,hu,hp⟩ := mem_nhds_iff.mp hO
  obtain ⟨φ,hφ,he⟩ := cut_exists hu (isCompact_singleton (x:=p)) (singleton_subset_iff.mpr hp)
  exact ⟨φ,⟨hφ.smooth,hφ.compact,hφ.inside.trans hs⟩,he _ (mem_singleton _)⟩

omit [FiniteDimensional ℝ E] in
lemma Cut.times (h : Cut O φ) (hf : ∀ x ∈ O, ContDiffAt ℝ ∞ f x) : Cut O (φ*f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,h.compact.mul_right,
    (closure_mono (Function.support_mul_subset_left _ _)).trans h.inside⟩
  by_cases hx : x ∈ tsupport φ
  · exact h.smooth.contDiffAt.mul (hf x (h.inside hx))
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hx] with p hp
  rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hp,zero_mul]

end Tangential.Wall
