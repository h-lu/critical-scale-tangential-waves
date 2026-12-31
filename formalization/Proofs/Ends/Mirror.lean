module
public import Proofs.Ends.Parts

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def R (a : ℝ) (p : Pt) : Pt := (p.1,a-p.2)
@[simp] lemma R_R (a : ℝ) (p : Pt) : R a (R a p) = p := by simp [R]

lemma preserved (a : ℝ) : MeasurePreserving (R a) volume volume := by
  let r : Pt ≃ᵐ Pt := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have hr : MeasurePreserving r volume volume :=
    (MeasurePreserving.id (volume:Measure ℝ)).prod (Measure.measurePreserving_neg (volume:Measure ℝ))
  have he : R a = move a ∘ r := by
    ext p
    · rfl
    change a-p.2 = -p.2+a
    ring
  rw [he]; exact (move_preserving a).comp hr

lemma embedding (a : ℝ) : MeasurableEmbedding (R a) :=
  (show Pt ≃ᵐ Pt from ⟨⟨R a,R a,R_R a,R_R a⟩,(preserved a).measurable,
    (preserved a).measurable⟩).measurableEmbedding

lemma mapped {S : Set Pt} (a : ℝ) (hS : MeasurableSet S) :
    MeasurePreserving (R a) (volume.restrict S) (volume.restrict (R a ⁻¹' S)) := by
  simpa [preimage_preimage, Function.comp_def] using
    (preserved a).restrict_preimage (hS.preimage (preserved a).measurable)

lemma R_int (S : Set Pt) (a : ℝ) (f : Field) :
    (∫ x in R a ⁻¹' S, f x) = ∫ x in S, f (R a x) := by
  simpa [preimage_preimage,Function.comp_def] using
    ((preserved a).setIntegral_preimage_emb (embedding a) f (R a ⁻¹' S)).symm

lemma R_slab (l : ℝ) : R l ⁻¹' slab l = slab l := by
  ext p
  simp only [slab,mem_preimage,mem_ofPred,R,mem_Ioo]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

variable {φ : Field}
lemma Smooth.mirror (h : Smooth φ) (a : ℝ) : Smooth (φ ∘ R a) := by
  refine ⟨h.reg.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)),?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (h.comp.isCompact.image (show Continuous (R a) by unfold R; fun_prop)) ?_
  exact fun x hx => ⟨R a x,subset_tsupport φ hx,R_R a x⟩

lemma dx_R (a : ℝ) (φ : Field) : dx (φ ∘ R a) = dx φ ∘ R a := rfl

lemma dy_R (a : ℝ) (h : Smooth φ) : dy (φ ∘ R a) = -(dy φ ∘ R a) := by
  ext p
  have hh := ((slice_y (h.reg.differentiable (by simp)) (R a p)).comp p.2
    ((hasDerivAt_id' _).const_sub a)).deriv
  rw [mul_neg_one] at hh
  exact hh

lemma ae_snd_ne (y : ℝ) : ∀ᵐ x : Pt, x.2 ≠ y :=
  Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ t : ℝ, t ≠ y from
    ae_iff.mpr (by simp))

lemma plane_measure :
    (volume : Measure Pt) = volume.restrict H + volume.restrict (R 0 ⁻¹' H) := by
  have h : R 0 ⁻¹' H =ᵐ[volume] Hᶜ := by
    filter_upwards [ae_snd_ne 0] with p hp
    simp only [mem_preimage,mem_compl_iff,H,halfRegion,mem_ofPred,R]
    rcases lt_or_gt_of_ne hp with hh|hh <;> constructor <;> intro h <;> linarith
  rw [Measure.restrict_congr_set h,Measure.restrict_add_restrict_compl H_open.measurableSet]

end Tangential.Ends
