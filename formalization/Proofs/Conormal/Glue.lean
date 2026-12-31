module
public import Proofs.Conormal.Continuous

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends TopologicalSpace
variable {c : Cells} {U W F φ : Field} {v : Jet}

lemma continuous_rep (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm none v)
    (he : Homogeneous univ (c.U W) v) : ∃ F : Field, Continuous F ∧ v.1 =ᵐ[volume] F := by
  choose O G ho hm hg ha using local_rep hc hw hv he
  let F : Field := fun p => G p p
  have heq (p : Pt) : EqOn F (G p) (O p) := by
    intro q hq
    have hh : G q =ᵐ[volume.restrict (O q ∩ O p)] G p := EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left (ha q).symm)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right (ha p))
    exact Wall.Flat.pointwise ((ho q).inter (ho p)) hh (hg q).continuousOn
      (hg p).continuousOn ⟨hm q,hq⟩
  refine ⟨F,continuous_iff_continuousAt.mpr (fun p => ?_),?_⟩
  · exact (hg p).continuousAt.congr (eventuallyEq_of_mem ((ho p).mem_nhds (hm p))
      (heq p).symm)
  obtain ⟨A,hA,hcov⟩ := isOpen_iUnion_countable O ho
  rw [show (⋃ i, O i) = univ from eq_univ_of_forall fun p => mem_iUnion.mpr ⟨p,hm p⟩] at hcov
  rw [EventuallyEq,← Measure.restrict_univ (μ:=volume),← hcov,ae_restrict_biUnion_iff O hA]
  intro p _
  filter_upwards [ha p,ae_restrict_mem (ho p).measurableSet] with x hx hp
  exact hx.trans (heq p hp).symm

lemma lap_test (hv : CellForm none v) (he : Homogeneous univ U v) (hm : Matched U)
    (ha : v.1 =ᵐ[volume] F) (ht : Smooth φ) :
    (∫ p, lap φ p * F p) = ∫ p, φ p * (2*U p*F p) := by
  have hh := weak_sum hv ht.dx ht.dy
  have hi := (((ht.dx.int (S:=univ) hv.2.1.1.2.1).add (ht.dx.dx.int hv.l2)).add
    ((ht.dy.int (S:=univ) hv.2.1.1.2.2).add (ht.dy.dy.int hv.l2)))
  have hj := test_int (S:=univ) (v:=v) ⟨hv.1,hv.2.1⟩ hm.1.continuous ht
  have h0 : (∫ p in univ, cross U v (jet φ) p) = 0 := he _ ht
  have hk := sub_eq_zero.mpr (hh.trans h0.symm)
  erw [← integral_sub hi hj] at hk
  rw [Measure.restrict_univ] at hk
  have hf : MemLp F 2 volume := (by simpa only [L2Cell,region,Measure.restrict_univ] using hv.l2 :
    MemLp v.1 2 volume).ae_eq ha
  have h₁ : MemLp (lap φ) 2 volume :=
    (((ht.dx.dx.reg.add ht.dy.dy.reg).continuous).memLp_of_hasCompactSupport
      (ht.dx.dx.comp.add ht.dy.dy.comp))
  have h₂ : MemLp (fun p => φ p*(2*U p)) 2 volume :=
    (ht.reg.continuous.mul (continuous_const.mul hm.1.continuous)).memLp_of_hasCompactSupport
      ht.comp.mul_right
  have h₃ : Integrable (fun p => φ p * (2*U p*F p)) volume := by
    simp only [← mul_assoc (φ _) (2 * U _)]
    exact h₂.integrable_mul hf
  erw [← sub_eq_zero,← integral_sub (show Integrable (fun p => lap φ p * F p) volume from
    h₁.integrable_mul hf) h₃]
  refine Eq.trans ?_ hk
  apply integral_congr_ae
  filter_upwards [ha] with p hp
  simp only [lap,cross,jet,Pi.add_apply,hp]
  ring

end Tangential.Conormal
