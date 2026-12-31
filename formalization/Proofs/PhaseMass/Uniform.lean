module
public import Proofs.PhaseMass.Taylor

/-! Local exponential estimates for parameter differences on one full period. -/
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

lemma bounds (hp : p ∈ U) (ha : 0 < a) (m : ℕ) :
    ∃ r > 0, Metric.closedBall p r ⊆ U ∧ ∃ B > 0, ∀ q ∈ Metric.closedBall p r,
      ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedFDeriv ℝ m (Function.uncurry f) ((q,t),s)‖ ≤
        B * exp (-a*|s|) := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.opened.mem_nhds hp)
  obtain ⟨B,hB,hb⟩ := PhaseJoint.compact h.family
    ((isCompact_closedBall p r).prod (isCompact_Icc (a:=0) (b:=T)))
    (prod_mono hr' (subset_univ _)) m ha
  refine ⟨r,hr,hr',B,hB,fun q hq t ht s => ?_⟩
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact hb (q,t) ⟨hq,ht⟩ s

lemma local_field : Local U (field f) := by
  intro p hp a ha
  obtain ⟨r,hr,hr',B,hB,hb⟩ := h.bounds hp ha 0
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq z
  have he : Function.Periodic (fun t => f (q,t)) T := h.period q (hr' hq)
  have hi := he.image_Icc h.pos 0
  rw [zero_add] at hi
  obtain ⟨t,ht,he⟩ := (hi.symm ▸ mem_range_self z.2 :
    f (q,z.2) ∈ (fun t => f (q,t)) '' Icc 0 T)
  change |f (q,z.2) z.1| ≤ _
  rw [← he]
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using!
    hb q hq t ht z.1

lemma local_input : Local U (fun p => (input T f p).val) := by
  intro p hp a ha
  obtain ⟨B,hB,hb⟩ := h.local_field p hp a ha
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,h.opened.mem_nhds hp] with q hq hq'
  rw [h.val hq']
  exact hq

lemma pointwise (hp : p ∈ U) :
    ∃ B > 0, ∀ᶠ q in 𝓝 p, ∀ z ∈ region (some T),
      |field f q z - field f p z - field (d (q-p) f) p z| ≤
        B * ‖q-p‖^2 * |exp (-1*|z.1|)| := by
  obtain ⟨r,hr,hr',B,hB,hb⟩ := h.bounds hp one_pos 2
  refine ⟨B,hB,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq z hz
  have ht : z.2 ∈ Icc 0 T := Ioo_subset_Icc_self hz
  have hc := ((convex_closedBall p r).prod (convex_singleton z.2)).prod (convex_singleton z.1)
  have hh := quadratic (F:=Function.uncurry f) hc
    (fun x hx => PhaseJoint.smoothAt h.family ⟨hr' hx.1.1,mem_univ _⟩ x.2)
    (show 0 ≤ B * exp (-1*|z.1|) by positivity)
    (by rintro ⟨⟨x,t⟩,s⟩ ⟨⟨hx,rfl⟩,rfl⟩; exact hb x hx _ ht _)
    (p:=((p,z.2),z.1)) ⟨⟨Metric.mem_closedBall_self hr.le,rfl⟩,rfl⟩
    (q:=((q,z.2),z.1)) ⟨⟨hq,rfl⟩,rfl⟩
  rw [h.gradient hp,abs_of_pos (exp_pos _),mul_right_comm B]
  simpa only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _),Real.norm_eq_abs] using! hh

end Bundle

end Tangential.PhaseMass
