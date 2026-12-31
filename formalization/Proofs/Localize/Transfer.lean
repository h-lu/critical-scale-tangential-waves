module
public import Proofs.Localize.Cut

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S T O : Set Pt} {u v η ξ φ : Field}

/-- Two open sets agree on the support region. -/
structure Agree (S T O : Set Pt) : Prop where
  first : IsOpen S
  second : IsOpen T
  opened : IsOpen O
  same : S ∩ O = T ∩ O

namespace Agree
variable (h : Agree S T O)
include h
lemma symm : Agree T S O := ⟨h.second,h.first,h.opened,h.same.symm⟩
lemma restrict : (μ S).restrict O = (μ T).restrict O := by
  rw [Measure.restrict_restrict h.opened.measurableSet,
    Measure.restrict_restrict h.opened.measurableSet,inter_comm O S,h.same,inter_comm]

lemma mass (hf : L S u) (hz : ∀ p ∉ O, u p = 0) : L T u := by
  have he : O.indicator u = u :=
    indicator_eq_self.mpr fun p hp => by_contra fun hn => hp (hz p hn)
  rw [← he]
  apply (memLp_indicator_iff_restrict h.opened.measurableSet.nullMeasurableSet).mpr
  rw [← h.restrict]; exact hf.restrict _

lemma transfer (f : Field) (hz : ∀ p ∉ O, f p = 0) :
    (∫ p in S, f p) = ∫ p in T, f p := by
  have he : O.indicator f = f :=
    indicator_eq_self.mpr fun p hp => by_contra fun hn => hp (hz p hn)
  rw [← he,setIntegral_indicator h.opened.measurableSet,
    setIntegral_indicator h.opened.measurableSet,h.same]

lemma image (hη : Cut O η) (hu : L S u) : L T (η*u) :=
  h.mass (hη.mul_L hu) fun p hp => by rw [Pi.mul_apply,hη.zero hp,zero_mul]

lemma test (hη : Cut O η) (hφ : testOn T φ) : testOn S (η*φ) := by
  refine ⟨hη.smooth.mul hφ.1,hη.compact.mul_right,?_⟩
  have he : tsupport (η*φ) ⊆ T ∩ O :=
    subset_inter (tsupport_mul_subset_right.trans hφ.2.2)
      (tsupport_mul_subset_left.trans hη.inside)
  rw [← h.same] at he
  exact he.trans inter_subset_left

lemma weak {e : Pt} (hη : Cut O η) (hξ : Cut O ξ)
    (hd : ∀ p, fderiv ℝ η p e = ξ p)
    (ht : ∀ f : Field, ContDiff ℝ ∞ f → HasCompactSupport f → L S (fun p => fderiv ℝ f p e))
    (hu : L S u) (hv : L S v) (hw : W h.first e u v) :
    W h.second e (η*u) (η*v+ξ*u) := by
  apply (w_iff h.second (loc (h.image hη hu)) (loc ((h.image hη hv).add (h.image hξ hu)))).mpr
  intro ψ hψ
  rw [← h.transfer (fun p => (η*v+ξ*u) p * ψ p)
    (fun p hp => by simp [hη.zero hp,hξ.zero hp]),
    ← h.transfer (fun p => (η*u) p * fderiv ℝ ψ p e)
    (fun p hp => by simp [hη.zero hp])]
  have he := (w_iff h.first (loc hu) (loc hv)).mp hw _ (h.test hη hψ)
  have hm : L S ψ := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
  have h₁ : Integrable (fun p => η p*v p*ψ p) (μ S) := (hη.mul_L hv).integrable_mul hm
  have h₂ : Integrable (fun p => ξ p*u p*ψ p) (μ S) := (hξ.mul_L hu).integrable_mul hm
  have h₃ : Integrable (fun p => η p*u p*fderiv ℝ ψ p e) (μ S) :=
    (hη.mul_L hu).integrable_mul (ht ψ hψ.1 hψ.2.1)
  have hp (p) : u p*fderiv ℝ (η*ψ) p e = ξ p*u p*ψ p + η p*u p*fderiv ℝ ψ p e := by
    rw [fderiv_mul (hη.smooth.differentiable (by simp) p) (hψ.1.differentiable (by simp) p)]
    simp only [add_apply,smul_apply,smul_eq_mul,hd]
    ring
  simp only [hp,show ∀ p, v p*(η*ψ) p = η p*v p*ψ p from fun p => by simp;ring] at he
  rw [integral_add h₂ h₃] at he
  simp only [Pi.add_apply,Pi.mul_apply,add_mul]
  rw [integral_add h₁ h₂,he]
  ring

end Agree

end Tangential.Wall
