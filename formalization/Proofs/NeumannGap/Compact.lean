module
public import Proofs.Spectrum.Basis

/-! Compact embedding when the lower growth bound has an arbitrary positive slope. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {A : Weight}

lemma graph_sq (u : graph A) :
    ‖u‖^2 = ‖J A u‖^2 + (‖D A u‖^2 + ‖M A u‖^2) := by
  simp only [← real_inner_self_eq_norm_sq,graph_inner]

lemma scale_graph (b : ℝ) (u : graph A) :
    ∃ v : graph (b • A), J _ v = J A u ∧ D _ v = D A u ∧ M _ v = b • M A u := by
  let x : Triple := WithLp.toLp 2 (J A u,WithLp.toLp 2 (D A u,b • M A u))
  suffices hx : x ∈ graph (b • A) from ⟨⟨x,hx⟩,rfl,rfl,rfl⟩
  apply (mem_graph _ x).mpr
  intro φ
  refine ⟨((mem_graph _ _).mp u.property φ).1,?_⟩
  have hw : testW (b • A) φ = b • testW A φ := by
    apply Lp.ext
    filter_upwards [testW_ae (b • A) φ,Lp.coeFn_smul b (testW A φ),testW_ae A φ]
      with t ht h₁ h₂
    simp [ht,h₁,h₂,mul_assoc]
  change ⟪testW (b • A) φ,J A u⟫ = ⟪test φ,b • M A u⟫
  rw [hw,real_inner_smul_left,real_inner_smul_right]
  exact congrArg (b * ·) (((mem_graph _ _).mp u.property φ).2)

lemma compact {b : ℝ} (ha : ∀ s, |s| ≤ (b * A s)^2) : IsCompactOperator (J A) := by
  have hc : IsCompactOperator (J (b • A)).toLinearMap := LineForm.compact ha
  apply (isCompactOperator_iff_image_closedBall_subset_compact (J A).toLinearMap
    (zero_lt_one : (0:ℝ) < 1)).mpr
  refine ⟨_,hc.isCompact_closure_image_closedBall (1+|b|),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,hd,hm⟩ := scale_graph b u
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  apply subset_closure
  refine ⟨v,?_,hv⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := (M_le u).trans hu
  have he : ‖v‖^2 = ‖u‖^2 - ‖M A u‖^2 + (|b| * ‖M A u‖)^2 := by
    rw [graph_sq,graph_sq u,hv,hd,hm,norm_smul,Real.norm_eq_abs]
    ring
  have hm' := mul_le_mul_of_nonneg_left hb (abs_nonneg b)
  have hm'' : (|b| * ‖M A u‖)^2 ≤ |b|^2 :=
    pow_le_pow_left₀ (by positivity) (by simpa using hm') _
  nlinarith [abs_nonneg b,norm_nonneg u,sq_nonneg ‖M A u‖]

end Tangential.NeumannGap

