module
public import Proofs.GrowingSmooth.Local

/-! The confining resolvent realizes the localized weak field by a continuous function. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSmooth
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest Galerkin
open TopologicalSpace

variable {V R f g ζ : Field} {c : Cells} {η a T : ℝ} {u : Jet}

lemma cut_rep (b : Galerkin.Frame c T) (h : Reduced V R η u)
    (ht : Wall.Cut (move a ⁻¹' slab T) ζ) :
    ∃ F : Field, Continuous F ∧ shift (ζ*u.1) (-a) =ᵐ[volume.restrict (slab T)] F := by
  let G := load c V (MovingTest.source V R η u) ζ u
  have hf : L2Cell (some T) (shift (ζ*u.1) (-a)) :=
    ((loc_l2 ht.smooth.continuous ht.compact (val h.form).compact).comp_measurePreserving
      (move_preserving (-a))).restrict _
  have hg : L2Cell (some T) (shift G (-a)) :=
    ((load_l2 b.lines h ht).comp_measurePreserving (move_preserving (-a))).restrict _
  have hi : hf.toLp _ = b.R (hg.toLp _) := by
    apply b.ext_inner
    intro w
    rw [b.R_green,b.R_input,pair_of_ae hf.coeFn_toLp (b.input_ae w),
      pair_of_ae hg.coeFn_toLp (D.ae w),← sub_eq_zero,Tangential.pair,Tangential.pair,region]
    erw [← integral_sub (hf.integrable_mul (w.good.operator b.lines.isUpper).l2)
      (hg.integrable_mul w.good.l2)]
    have hz := local_identity c h ht (smooth_shift w.good.smooth a)
    rw [← shift_integral _ (-a)] at hz
    have he : A c.upper (shift w.val a) = shift (A c.upper w.val) a := by
      rw [A,lap_shift (c2 w.good.smooth)]
      rfl
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans ?_
    · intro p hp
      have h0 : (p.1,p.2 + -a) ∉ move a ⁻¹' slab T := by simpa [move,region] using hp
      simp [G,shift,load,ht.zero h0,ht.x.zero h0,ht.y.zero h0,ht.x.x.zero h0,ht.y.y.zero h0]
    rw [he] at hz
    simpa only [Pi.mul_apply,shift,add_neg_cancel_right,neg_add_cancel_right,Prod.mk.eta,G] using hz
  refine ⟨_,(b.B (hg.toLp _)).continuous,?_⟩
  exact hf.coeFn_toLp.symm.trans ((EventuallyEq.of_eq
    (congrArg (fun x : Galerkin.H T => (x : Field)) hi)).trans (b.R_ae _))

lemma local_rep (hc : c.Lines) (h : Reduced V R η u) (p : Pt) :
    ∃ O : Set Pt, ∃ F : Field, IsOpen O ∧ p ∈ O ∧ Continuous F ∧ u.1 =ᵐ[volume.restrict O] F := by
  obtain ⟨b⟩ := frame hc (show (0:ℝ) < 2 by norm_num)
  let a := 1-p.2
  have hq : move a p ∈ slab 2 := by
    change p.2 + (1-p.2) ∈ Ioo 0 2
    constructor <;> linarith
  have hm : Continuous (move a) := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have ho := (Ends.slab_o 2).preimage hm
  obtain ⟨ζ,hζ,hh⟩ := Wall.cut_at (ho.mem_nhds (show p ∈ move a ⁻¹' slab 2 from hq))
  obtain ⟨F,hF,hg⟩ := cut_rep b h hζ
  obtain ⟨O,h₁,h₂,h₃⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds (show p ∈ move a ⁻¹' slab 2 from hq)) hh)
  have h' := ((move_preserving a).restrict_preimage (Ends.slab_o 2).measurableSet).quasiMeasurePreserving
  refine ⟨O,F ∘ move a,h₂,h₃,hF.comp hm,?_⟩
  have hs : O ⊆ move a ⁻¹' slab 2 := h₁.trans inter_subset_left
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (h'.ae_eq_comp hg),
    ae_restrict_mem h₂.measurableSet] with x hx hx'
  have hh' : ζ x = 1 := (h₁ hx').2
  simpa only [Function.comp_apply,Pi.mul_apply,hh',one_mul,shift,move,add_neg_cancel_right,Prod.mk.eta]
    using hx

lemma continuous_rep (hc : c.Lines) (h : Reduced V R η u) :
    ∃ F : Field, Continuous F ∧ u.1 =ᵐ[volume] F := by
  choose O G ho hm hg ha using local_rep hc h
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


end Tangential.GrowingSmooth

