module
public import Proofs.ModeReverse.Axis

/-! Both local jets and both variational pairings transform under reversal. -/
@[expose] public noncomputable section
namespace Tangential.ModeReverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data ModeWeak ModeWeight

variable {c : Cells} {f u r R W φ : Field} {a η : ℝ} {σ : Line}

lemma cap (hf : Capped a f) : Capped a (rev f) := by
  intro T
  obtain ⟨C,hC,he⟩ := hf T
  exact ⟨C,hC,fun p hp => he (p.1,-p.2) (by simpa only [abs_neg] using hp)⟩

lemma member (hf : Member a f) : Member a (rev f) := by
  refine ⟨regular hf.reg,cap hf.val,cap hf.normal,?_⟩
  rw [y (hf.reg.differentiable one_ne_zero)]
  simpa only [Capped,Pi.smul_apply,smul_eq_mul,neg_one_mul,abs_neg] using cap hf.tangent

lemma mirrored (hf : Ends.Smooth f) : Ends.Smooth (rev f) := by
  rw [mirror]
  exact hf.mirror _

lemma integral (f : Field) : (∫ p, rev f p) = ∫ p, f p := by
  rw [mirror]
  exact (Ends.preserved 0).integral_comp (Ends.embedding 0) f

lemma integrable (hf : Integrable f) : Integrable (rev f) := by
  rw [mirror]
  exact (Ends.preserved 0).integrable_comp_of_integrable hf

lemma pairing_rev (c : Cells) (W : Field) (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ ∞ φ) :
    pairing c (rev W) (jet (rev f)) (rev φ) = rev (pairing c W (jet f) φ) := by
  ext p
  simp only [pairing,jet,potential,normalized,x,y (hf.differentiable one_ne_zero),
    y (hφ.differentiable (by simp)),Pi.smul_apply,smul_eq_mul,neg_one_mul,neg_mul_neg,rev]

lemma reversed (ha : 0 < a) (hf : Member a f) (hu : Member a (reflect R f))
    (hr : MovingTest.Good R) (he : WeakZero c W R η (jet f,jet (reflect R f))) :
    WeakZero c (rev W) (rev R) η (jet (rev f),jet (reflect (rev R) (rev f))) := by
  rw [reflection]
  refine ⟨(member hf).form ha,(member hu).form ha,EventuallyEq.rfl,?_,?_⟩
  · intro hz
    have h0 := ((regular hf.reg).continuous.ae_eq_iff_eq volume continuous_zero).mp hz
    have heq : f = 0 := (invol f).symm.trans (congrArg rev h0)
    exact he.2.2.2.1 (EventuallyEq.of_eq heq)
  intro φ hd hc
  obtain ⟨hd',hc'⟩ := mirrored ⟨hd,hc⟩
  obtain ⟨hi,hj,hh⟩ := he.2.2.2.2 (rev φ) hd' hc'
  have hk := (mirror_test hr (MovingTest.good_of_rapid (MovingTest.compact_rapid hd' hc'))
    (MovingTest.of_compact hc')).1
  have h₁ := pairing_rev c W hf.reg hd'
  have h₂ := pairing_rev c W hu.reg hk.smooth
  rw [invol] at h₁
  rw [← reflection R (rev φ),invol] at h₂
  dsimp only
  rw [h₁,h₂,integral,integral]
  exact ⟨integrable hi,integrable hj,hh⟩

end Tangential.ModeReverse
