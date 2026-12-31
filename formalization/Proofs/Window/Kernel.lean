module
public import Proofs.Flat.Gain

/-! Local averaging on the half-plane. Kernels need only be bounded,
measurable and compactly supported. The pullbacks of a fixed kernel
form a norm-continuous family of functionals on the mass space. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

structure Window where
  val : Field
  meas : Measurable val
  supp : HasCompactSupport val
  bdd : ∃ B : ℝ, ∀ p, ‖val p‖ ≤ B

namespace Window
variable (a b : Window)

lemma mass : MemLp a.val 2 volume := by
  obtain ⟨B,h⟩ := a.bdd
  have hh : MemLp ((tsupport a.val).indicator (fun _ => B)) 2 volume :=
    memLp_indicator_const 2 a.supp.isCompact.measurableSet.nullMeasurableSet B (Or.inr a.supp.isCompact.measure_lt_top.ne)
  refine hh.mono a.meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport a.val
  · rw [indicator_of_mem hp]; exact (h p).trans (le_abs_self _)
  rw [image_eq_zero_of_notMem_tsupport hp,norm_zero]
  exact norm_nonneg _

lemma integrable : Integrable a.val :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport a.val)).mp
    ((a.mass.locallyIntegrable (by norm_num)).integrableOn_isCompact a.supp.isCompact)

abbrev cut := LpToLpRestrictCLM Pt ℝ ℝ volume 2 D
def atPt (z : Pt) : M :=
  cut (Lp.compMeasurePreserving _ (measurePreserving_sub_right volume z) (a.mass.toLp _))

lemma at_rep (z : Pt) : ⇑(a.atPt z) =ᵐ[μ D] (fun p => a.val (p-z)) := by
  refine (LpToLpRestrictCLM_coeFn ℝ D _).trans (ae_restrict_of_ae ?_)
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_sub_right volume z)).trans
    (a.mass.coeFn_toLp.comp_tendsto (measurePreserving_sub_right volume z).quasiMeasurePreserving.tendsto_ae)

lemma at_cont : Continuous a.atPt := by
  let F : C(Pt × Pt,Pt) := ⟨fun p => p.2 - p.1,by fun_prop⟩
  exact cut.continuous.comp ((continuous_const (y:=a.mass.toLp _)).compMeasurePreservingLp
    F.curry.continuous (fun z => measurePreserving_sub_right volume z) (by norm_num))

def bound := ‖cut‖ * ‖a.mass.toLp _‖
lemma at_bound (z : Pt) : ‖a.atPt z‖ ≤ a.bound := by
  unfold atPt bound
  exact cut.le_opNorm _ |>.trans_eq (congrArg _ (Lp.norm_compMeasurePreserving _ _))

def K (u : M) : SupField :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => ⟪u,a.atPt z⟫, continuous_const.inner a.at_cont⟩
    (‖u‖*a.bound + ‖u‖*a.bound) fun z w => by
      rw [dist_eq_norm]
      apply (norm_sub_le ..).trans
      exact add_le_add ((norm_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_left (a.at_bound z) (norm_nonneg _)))
        ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (a.at_bound w) (norm_nonneg _)))

def lin : M →ₗ[ℝ] SupField :=
  (⟨⟨a.K,fun u v => BoundedContinuousFunction.ext fun p => inner_add_left (𝕜:=ℝ) u v (a.atPt p)⟩,
      fun r u => BoundedContinuousFunction.ext fun p => by
        change ⟪r • u,a.atPt p⟫ = r * ⟪u,a.atPt p⟫
        rw [real_inner_smul_left]⟩ : M →ₗ[ℝ] SupField)

def op : M →L[ℝ] SupField :=
  a.lin.mkContinuous a.bound fun u => by
      change ‖a.K u‖ ≤ a.bound * ‖u‖
      rw [BoundedContinuousFunction.norm_le (mul_nonneg
        ((norm_nonneg (a.atPt 0)).trans (a.at_bound 0)) (norm_nonneg u))]
      intro z
      change ‖⟪u,a.atPt z⟫‖ ≤ _
      rw [mul_comm]
      exact (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (a.at_bound z) (norm_nonneg _))

lemma op_apply (u : M) (z : Pt) : a.op u z = ⟪u,a.atPt z⟫ := rfl
lemma formula (u : M) (z : Pt) : a.op u z = ∫ p in D, u p * a.val (p-z) :=
  inner_eq EventuallyEq.rfl (a.at_rep z)

def ofTest (φ : Test D) : Window :=
  ⟨φ.val,φ.property.1.continuous.measurable,φ.property.2.1,
    φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous⟩

end Window
end Tangential.Wall.Flat
