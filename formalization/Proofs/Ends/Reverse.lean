module
public import Proofs.Ends.Even

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {l : ℝ} {v : Jet} {φ : Field}

lemma slab_o (l : ℝ) : IsOpen (slab l) := isOpen_Ioo.preimage continuous_snd
lemma slab_mem (l : ℝ) : ∀ᵐ x ∂volume.restrict (slab l), x.2 ∈ Ioo 0 l :=
  ae_restrict_mem (slab_o l).measurableSet

def back (l : ℝ) (v : Jet) : Jet := (v.1 ∘ R l,v.2.1 ∘ R l,-(v.2.2 ∘ R l))

lemma map_slab (l : ℝ) : MeasurePreserving (R l) (volume.restrict (slab l))
    (volume.restrict (slab l)) := by
  simpa only [R_slab] using mapped l (slab_o l).measurableSet

lemma int_slab (l : ℝ) (f : Field) :
    (∫ x in slab l, f x) = ∫ x in slab l, f (R l x) := by
  simpa only [R_slab] using R_int (slab l) l f

lemma test_back (ht : testOn (slab l) φ) : testOn (slab l) (φ ∘ R l) := by
  have hm := (Smooth.mirror ⟨ht.1,ht.2.1⟩ l)
  refine ⟨hm.reg,hm.comp,?_⟩
  calc
    tsupport (φ ∘ R l) ⊆ R l ⁻¹' tsupport φ := closure_minimal
      (fun _ hx => subset_tsupport φ hx)
      ((isClosed_tsupport _).preimage (show Continuous (R l) by unfold R; fun_prop))
    _ ⊆ R l ⁻¹' slab l := preimage_mono ht.2.2
    _ = _ := R_slab _

lemma test_reverse (h : StripTest (slab l) v) : StripTest (slab l) (back l v) := by
  have hs := map_slab l
  have hw : SquareJet (slab l) (back l v) :=
    ⟨h.2.1.1.comp_measurePreserving hs,h.2.1.2.1.comp_measurePreserving hs,
      (h.2.1.2.2.comp_measurePreserving hs).neg⟩
  refine ⟨⟨Wall.loc hw.1,Wall.loc hw.2.1,Wall.loc hw.2.2,?_⟩,hw,?_⟩
  · intro φ ht
    obtain ⟨hx,hy⟩ := h.1.2.2.2 _ (test_back ht)
    rw [dx_R] at hx
    rw [dy_R _ ⟨ht.1,ht.2.1⟩] at hy
    constructor
    · rw [int_slab l (fun p => (back l v).2.1 p * φ p),
        int_slab l (fun p => (back l v).1 p * dx φ p)]
      simpa only [back,Function.comp_apply,R_R] using hx
    rw [int_slab l (fun p => (back l v).2.2 p * φ p),
      int_slab l (fun p => (back l v).1 p * dy φ p)]
    simp only [back,Function.comp_apply,R_R,Pi.neg_apply,neg_mul,mul_neg,integral_neg,neg_neg] at hy ⊢
    rw [hy]
  exact (hs.integrable_comp_emb (embedding l)).mpr h.2.2

end Tangential.Ends
