module
public import Proofs.Arc.Length

@[expose] public noncomputable section
namespace Tangential.Arc
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {v : Line} {T : ℝ}

lemma length_smooth (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (length v) := by
  have h := length_der hv.continuous
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (h t).differentiableAt,by rwa [show deriv (length v) = v from funext
    fun t => (h t).deriv]⟩

lemma length_inverse (hv : ContDiff ℝ ∞ v) (hp : ∀ x, 0 < v x)
    (hT : 0 < T) (ht : Function.Periodic v T) :
    ∃ k : Line, Function.LeftInverse k (length v) ∧ Function.RightInverse k (length v) ∧
      ContDiff ℝ ∞ k ∧ (∀ t, HasDerivAt k (v (k t))⁻¹ t) ∧
      ∀ x, k (x+length v T) = k x + T := by
  let H : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective (length v)
    (length_mono hv.continuous hp) (length_onto hv.continuous hp hT ht)).toHomeomorph
  have h₁ (t) : H.symm (length v t) = t := H.symm_apply_apply t
  have h₂ (t) : length v (H.symm t) = t := H.apply_symm_apply t
  refine ⟨H.symm,h₁,h₂,H.contDiff_symm_deriv (f':=v) (fun t => (hp t).ne')
    (length_der hv.continuous) (length_smooth hv),fun t => ?_,fun x => ?_⟩
  · exact HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt
      (length_der hv.continuous _) (hp _).ne' (Eventually.of_forall h₂)
  apply (length_mono hv.continuous hp).injective
  rw [h₂,length_shift hv.continuous ht,h₂]

lemma relabel_angle {k : Line} (hT : 0 < T) (hL : 0 < length v T)
    (hk : Function.RightInverse k (length v)) (hs : ∀ t, k (t+length v T) = k t + T)
    (hv : Continuous v) (hp : Function.Periodic v T) (x y : ℝ) :
    SameAngle T (k x) (k y) ↔ SameAngle (length v T) x y := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have he := shift_int hT (length_shift hv hp) m (k y)
    rw [show k y + m * T = k x by linarith only [hm],hk,hk] at he
    linarith only [he]
  rintro ⟨m,hm⟩
  refine ⟨m,?_⟩
  have he := shift_int hL hs m y
  rw [show y + m * length v T = x by linarith only [hm]] at he
  linarith only [he]

end Tangential.Arc
