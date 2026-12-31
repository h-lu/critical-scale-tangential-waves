module
public import Proofs.Neumann.Boundary
import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {b : Jet} {u F r s t : Field}

lemma coord_smooth (hs : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) :
    ContDiffOn ℝ ∞ (dx u) S ∧ ContDiffOn ℝ ∞ (dy u) S := by
  have hf := hu.fderiv_of_isOpen hs (m:=∞) (by simp)
  have hd := hu.differentiableOn (by simp)
  exact ⟨(hf.clm_apply (contDiffOn_const (c:=((1,0):Pt)))).congr
      (fun z hz => dx_eq ((hd z hz).differentiableAt (hs.mem_nhds hz))),
    (hf.clm_apply (contDiffOn_const (c:=((0,1):Pt)))).congr
      (fun z hz => dy_eq ((hd z hz).differentiableAt (hs.mem_nhds hz)))⟩

lemma ae_grad (hs : IsOpen S) (hb : WeakJet S b)
    (hu : ContDiffOn ℝ 1 u S) (hi : b.1 =ᵐ[μ S] u) :
    b.2.1 =ᵐ[μ S] dx u ∧ b.2.2 =ᵐ[μ S] dy u := by
  have hh := (weak_iff hs).mp hb
  have hk := (weak_iff hs).mp (smooth_weak hs hu)
  exact ⟨(hh.1.congr_ae hi).ae_eq hk.1,(hh.2.congr_ae hi).ae_eq hk.2⟩

lemma test_lap (hs : IsOpen S) (hb : WeakJet S b) (he : equation S b F)
    (hu : ContDiffOn ℝ ∞ u S) (hi : b.1 =ᵐ[μ S] u) {φ : Field} (ht : testOn S φ) :
    (∫ p, dx (dx u) p * φ p) + (∫ p, dy (dy u) p * φ p) = -(∫ p, F p * φ p) := by
  obtain ⟨hx,hy⟩ := coord_smooth hs hu
  have hx' := ((smooth_weak hs (hx.of_le (by simp))).2.2.2 φ ht).1
  have hy' := ((smooth_weak hs (hy.of_le (by simp))).2.2.2 φ ht).2
  obtain ⟨e₁,e₂⟩ := ae_grad hs hb (hu.of_le (by simp)) hi
  have hh := he _ (test_form hs ⟨φ,ht⟩)
  change (∫ p in S, b.2.1 p * dx φ p) + (∫ p in S, b.2.2 p * dy φ p) =
    ∫ p in S, F p * φ p at hh
  have ex : (∫ p in S, b.2.1 p * dx φ p) = ∫ p in S, dx u p * dx φ p :=
    integral_congr_ae (e₁.mul EventuallyEq.rfl)
  have ey : (∫ p in S, b.2.2 p * dy φ p) = ∫ p in S, dy u p * dy φ p :=
    integral_congr_ae (e₂.mul EventuallyEq.rfl)
  rw [← compact_eq ht.2.2,← compact_eq ht.2.2,← compact_eq ht.2.2,← hh,ex,ey,neg_add]
  exact congrArg₂ (· + ·) hx' hy'

lemma interior (hs : IsOpen S) (hb : WeakJet S b) (he : equation S b F)
    (hu : ContDiffOn ℝ ∞ u S) (hi : b.1 =ᵐ[μ S] u) {G : Field}
    (hf : ContinuousOn G S) (hg : F =ᵐ[μ S] G) :
    ∀ p ∈ S, -lap u p = G p := by
  obtain ⟨hx,hy⟩ := coord_smooth hs hu
  have hx' := (coord_smooth hs hx).1.continuousOn
  have hy' := (coord_smooth hs hy).2.continuousOn
  have hl : ContinuousOn (lap u) S := hx'.add hy'
  have h₁ := hx'.locallyIntegrableOn (μ:=volume) hs.measurableSet
  have h₂ := hy'.locallyIntegrableOn (μ:=volume) hs.measurableSet
  have h₃ := hf.locallyIntegrableOn (μ:=volume) hs.measurableSet
  have hh : lap u + G =ᵐ[μ S] (0 : Field) := by
    rw [EventuallyEq,ae_restrict_iff' hs.measurableSet]
    apply hs.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((h₁.add h₂).add h₃)
    intro φ hφ hc ht
    have ht' := test_lap hs hb he hu hi (φ:=φ) ⟨hφ,hc,ht⟩
    have hg' : (∫ p, F p * φ p) = ∫ p, G p * φ p := by
      rw [← compact_eq ht,← compact_eq ht]
      exact integral_congr_ae (hg.mul EventuallyEq.rfl)
    rw [hg'] at ht'
    have hr := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₁ hφ.continuous hc ht
    have hs' := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₂ hφ.continuous hc ht
    have hw := LocallyIntegrableOn.integrable_smul_left_of_hasCompactSupport h₃ hφ.continuous hc ht
    change (∫ p, φ p • (dx (dx u) p + dy (dy u) p + G p)) = 0
    simp only [smul_add]
    have hj : Integrable (fun p => φ p • dx (dx u) p + φ p • dy (dy u) p) := hr.add hs'
    rw [integral_add hj hw,integral_add hr hs',← eq_neg_iff_add_eq_zero]
    simpa only [smul_eq_mul,mul_comm] using ht'
  intro p hp
  exact neg_eq_of_add_eq_zero_right (Flat.pointwise hs hh (hl.add hf) continuousOn_const hp)

end Tangential.Wall
