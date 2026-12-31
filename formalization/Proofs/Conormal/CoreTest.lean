module
public import Proofs.Conormal.Reflect

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {U f g : Field} {T l : ℝ} {v : Jet} {p q : Line}

lemma tensor_int (hp : compactLine p) (hq : compactLine q) (hf : IntegrableOn f (slab T)) :
    IntegrableOn (f*tensor p q) (slab T) := by
  have ht := tensor_test hp hq
  obtain ⟨B,hB⟩ := ht.2.1.exists_bound_of_continuous ht.1.continuous
  exact hf.mul_bdd ht.1.continuous.aestronglyMeasurable (Eventually.of_forall hB)

lemma core_test (he : Homogeneous (slab T) U v) (hm : Matched U)
    (hv : CellForm (some T) v) (hf : Core T f)
    (hp : compactLine p) (hq : compactLine q) :
    (∫ x in slab T, cross U v (jet f) x * tensor p q x) +
    (∫ x in slab T, (v.2.1*f) x * tensor (deriv p) q x) +
    (∫ x in slab T, (v.2.2*f) x * tensor p (deriv q) x) = 0 := by
  have h := tensor_test hp hq
  have ht : Smooth (f*tensor p q) := ⟨hf.smooth.mul h.1,h.2.1.mul_left⟩
  have hi := tensor_int hp hq (T:=T) (hv.qpair (hf.form hv.2.2.1) hm)
  have hx := tensor_int hp.der hq (T:=T) (hv.2.1.1.2.1.integrable_mul hf.l2)
  have hy := tensor_int hp hq.der (T:=T) (hv.2.1.1.2.2.integrable_mul hf.l2)
  erw [← integral_add hi hx,← integral_add (hi.add hx) hy]
  refine Eq.trans ?_ (he _ ht)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [cross,jet,Pi.add_apply,Pi.mul_apply,dx_mul hf.diff (h.1.differentiable (by simp)),
    dy_mul hf.diff (h.1.differentiable (by simp)),dx_tensor,dy_tensor]
  ring

lemma full_test (he : Homogeneous (slab T) U v) (hm : Matched U)
    (hv : CellForm (some T) v) (hf : Core T f) : energy (some T) U v (jet f) = 0 := by
  have h0 := tensor_limit (t:=some T) (hv.qpair (hf.form hv.2.2.1) hm) cutoff_lim cutoff_lim
  have h1 := tensor_limit (t:=some T) (f:=v.2.1*f)
    (hv.2.1.1.2.1.integrable_mul hf.l2) cutoff_der_lim cutoff_lim
  have h2 := tensor_limit (t:=some T) (f:=v.2.2*f)
    (hv.2.1.1.2.2.integrable_mul hf.l2) cutoff_lim cutoff_der_lim
  have h := (h0.add h1).add h2
  simp only [mul_zero,mul_one,add_zero] at h
  apply tendsto_nhds_unique h
  exact tendsto_const_nhds.congr (fun n =>
    (core_test he hm hv hf (cutoff_compact n) (cutoff_compact n)).symm)

end Tangential.Conormal
