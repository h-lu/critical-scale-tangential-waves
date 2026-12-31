module
public import Proofs.Window.Kernel

public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

namespace Window
variable (a b : Window) (u : M)

lemma pair_int : Integrable (fun z : Pt × Pt => b.val z.1 * (u z.2 * a.val (z.2-z.1)))
    (volume.prod (μ D)) := by
  let S := tsupport a.val + tsupport b.val
  have hc : IsCompact S := a.supp.isCompact.add b.supp.isCompact
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact hc
  obtain ⟨B,hB⟩ := a.bdd
  refine (((b.integrable.mul_prod (hi.integrable_indicator hc.measurableSet)).mul_bdd
    ((a.meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable)
    (Eventually.of_forall fun z => hB _))).congr ?_
  filter_upwards with ⟨q,p⟩
  simp only [Function.comp_apply,Pi.sub_apply,mul_assoc]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
  rw [indicator_of_notMem hp,zero_mul,mul_zero]
  by_cases hq : q ∈ tsupport b.val
  · have hn : p-q ∉ tsupport a.val := fun h =>
      hp (mem_add.mpr ⟨_,h,_,hq,sub_add_cancel _ _⟩)
    rw [image_eq_zero_of_notMem_tsupport hn,mul_zero,mul_zero]
  rw [image_eq_zero_of_notMem_tsupport hq,zero_mul]

lemma pair_eq : (∫ q, b.val q * a.op u q) =
    ∫ p in D, u p * (∫ q, b.val q * a.val (p-q)) := by
  simp_rw [formula,← integral_const_mul]
  rw [integral_integral_swap (f:=fun q p => b.val q * (u p * a.val (p-q))) (a.pair_int b u)]
  simp only [mul_left_comm]

lemma interchange : (∫ q, b.val q * a.op u q) = ∫ q, a.val q * b.op u q := by
  rw [pair_eq,pair_eq]
  apply setIntegral_congr_fun opened.measurableSet
  intro p _
  dsimp only
  congr 1
  rw [← integral_sub_left_eq_self (fun q => b.val q * a.val (p-q)) volume p]
  simp only [sub_sub_cancel,mul_comm]

end Window

end Tangential.Wall.Flat
