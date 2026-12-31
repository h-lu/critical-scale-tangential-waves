module
public import Proofs.Conormal.Dual

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends Galerkin
variable {c : Cells} {U W η : Field} {v : Jet} {T : ℝ}

lemma cut_rep (b : Frame c T) (hw : PositiveCell c.upper W) (hv : CellForm none v)
    (he : Homogeneous univ (c.U W) v) (h : Wall.Cut (slab T) η) :
    ∃ F : Field, Continuous F ∧ (η*v.1) =ᵐ[volume.restrict (slab T)] F := by
  have hμ : volume.restrict (slab T) ≤ (volume : Measure Pt).restrict univ :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hm := (b.lines.matched_iff _).mpr (.inr hw)
  have hf : L2Cell (some T) (η*v.1) := (h.mul_L hv.l2).mono_measure hμ
  have hg : L2Cell (some T) (source W η v) := (source_l2 hw h hv).mono_measure hμ
  have hi : hf.toLp _ = b.R (hg.toLp _) := by
    apply b.ext_inner
    intro u
    rw [b.R_green,b.R_input,pair_of_ae hf.coeFn_toLp (b.input_ae u),
      pair_of_ae hg.coeFn_toLp (D.ae u),← sub_eq_zero,pair,pair,region]
    erw [← integral_sub (hf.integrable_mul (u.good.operator b.lines.isUpper).l2)
      (hg.integrable_mul u.good.l2)]
    have hz := local_identity hv he hm h u.good.smooth
    rw [Measure.restrict_univ] at hz
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hz
    intro p hp
    simp [source,h.zero hp,h.x.zero hp,h.y.zero hp,h.x.x.zero hp,h.y.y.zero hp]
  refine ⟨_,(b.B (hg.toLp _)).continuous,?_⟩
  exact hf.coeFn_toLp.symm.trans ((EventuallyEq.of_eq
    (congrArg (fun x : Galerkin.H T => (x : Field)) hi)).trans (b.R_ae _))

lemma Homogeneous.translate (h : Homogeneous univ U v) (r : ℝ) :
    Homogeneous univ (shift U r) (shiftJet v r) := by
  intro φ ht
  have hs := shift_test (f:=φ) ⟨ht.reg,ht.comp,subset_univ _⟩ (-r)
  have hh := h _ ⟨hs.1,hs.2.1⟩
  change (∫ p in univ, cross U v (jet (shift φ (-r))) p) = 0 at hh
  rw [Measure.restrict_univ,← shift_integral _ r] at hh
  simpa only [StripPairing,cross,jet,dx_shift,dy_shift (ht.reg.differentiable (by simp)),
    shiftJet,shift,add_neg_cancel_right,Measure.restrict_univ] using hh

lemma local_rep (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellForm none v)
    (he : Homogeneous univ (c.U W) v) (p : Pt) :
    ∃ O : Set Pt, ∃ F : Field, IsOpen O ∧ p ∈ O ∧ Continuous F ∧ v.1 =ᵐ[volume.restrict O] F := by
  obtain ⟨b⟩ := frame hc (show (0:ℝ) < 2 by norm_num)
  let a := 1-p.2
  let q := move a p
  have hq : q ∈ slab 2 := by
    change p.2 + (1-p.2) ∈ Ioo 0 2
    constructor <;> linarith
  obtain ⟨η,hη,hh⟩ := Wall.cut_at ((slab_o 2).mem_nhds hq)
  obtain ⟨F,hF,hg⟩ := cut_rep b (hw.shift (-a)) (hv.translate (-a)) (he.translate (-a)) hη
  obtain ⟨V,h₁,h₂,h₃⟩ := mem_nhds_iff.mp (inter_mem ((slab_o 2).mem_nhds hq) hh)
  have hc' : Continuous (move a) := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hs : V ⊆ slab 2 := h₁.trans inter_subset_left
  have h' := ((move_preserving a).restrict_preimage h₂.measurableSet).quasiMeasurePreserving
  refine ⟨move a ⁻¹' V,F ∘ move a,h₂.preimage hc',h₃,hF.comp hc',?_⟩
  filter_upwards [h'.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hs hg),
    ae_restrict_mem (h₂.measurableSet.preimage hc'.measurable)] with x hx hx'
  have hh' : η (move a x) = 1 := (h₁ hx').2
  change η (x.1,x.2+a) = 1 at hh'
  simpa only [Function.comp_apply,Pi.mul_apply,hh',one_mul,shiftJet,shift,move,add_neg_cancel_right,Prod.mk.eta]
    using hx

end Tangential.Conormal
