module
public import Proofs.PowerTrial.Cost

/-! Small Rayleigh quotients on finite nodal intervals and either side of a pulse. -/
@[expose] public noncomputable section
namespace Tangential.PowerTrial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Ends Deformation MovingTest GrowingFlux PowerForm

variable {q p : Line} {l r e w z x y K B ε : ℝ} {I : Set ℝ}


def Simple (q : Line) := ∀ z, q z = 0 → deriv q z ≠ 0

def Trial (q : Line) (I : Set ℝ) (ε : ℝ) :=
  ∃ p, compactLine p ∧ tsupport p ⊆ I ∧ 0 < (∫ z, ((p*q) z)^2) ∧
    (∫ z, gradient p q z) ≤ ε * ∫ z, ((p*q) z)^2

lemma inner_mass (h : Profile q) (hs : Simple q) (hx : x < y) :
    0 < ∫ z in Icc x y, q z^2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.le]
  refine intervalIntegral.integral_pos hx (h.smooth.continuous.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ?_
  by_contra! hh
  let m := (x+y)/2
  have hm : m ∈ Ioo x y := ⟨by unfold m; linarith,by unfold m; linarith⟩
  have hz : q =ᶠ[𝓝 m] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with z hz
    exact sq_eq_zero_iff.mp (le_antisymm (hh z (Ioo_subset_Icc_self hz)) (sq_nonneg _))
  exact hs m hz.self_of_nhds (by rw [hz.deriv_eq,deriv_zero]; rfl)

lemma trial (h : Profile q) (hs : Simple q) (hx : x < y) (hε : 0 < ε)
    (he : ∀ K > 0, ∀ δ > 0, ∃ l r e w, Transition q K δ l e ∧ Transition q K δ r w ∧
      l+e ≤ x ∧ y ≤ r-w ∧ Ioo l r ⊆ I) : Trial q I ε := by
  obtain ⟨K,hK,hk⟩ := ramp_bound
  have hm := inner_mass h hs hx
  obtain ⟨l,r,e,w,hl,hr,hx',hy',hi⟩ := he K hK _ (half_pos (mul_pos hε hm))
  have hw : Width l r e w := ⟨hl.1,hr.1,hx'.trans (hx.le.trans hy')⟩
  have ht := retained h hw hx' hy'
  refine ⟨_,cap_compact hw,(cap_support hw).trans hi,hm.trans_le ht,?_⟩
  exact (cap_gradient h hK hk hl hr hw.room).trans ((add_halves _).trans_le
    (mul_le_mul_of_nonneg_left ht hε.le))

lemma finite (h : Profile q) (hs : Simple q) (hl : q l = 0) (hr : q r = 0)
    (hlr : l < r) (hε : 0 < ε) : Trial q (Ioo l r) ε := by
  obtain ⟨x,hx,hx'⟩ := exists_between hlr
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  apply trial h hs hy hε
  intro K hK δ hδ
  obtain ⟨e,he,h₁⟩ := near h hl hK hδ (sub_pos.mpr hx)
  obtain ⟨w,hw,h₂⟩ := near h hr hK hδ (sub_pos.mpr hy')
  exact ⟨l,r,e,w,h₁,h₂,by linarith only [he],by linarith only [hw],Subset.rfl⟩

lemma half (h : Profile q) (hs : Simple q) (hl : q l = 0) (hε : 0 < ε) :
    Trial q (Iio l) ε ∧ Trial q (Ioi l) ε := by
  constructor
  · apply trial h hs (show l-2 < l-1 by linarith) hε
    intro K hK δ hδ
    obtain ⟨e,_,he⟩ := far h hK hδ
    obtain ⟨w,hw,h₂⟩ := near h hl hK hδ one_pos
    exact ⟨l-2-e,l,e,w,he _,h₂,by linarith only,by linarith only [hw],fun _ hz => hz.2⟩
  apply trial h hs (show l+1 < l+2 by linarith) hε
  intro K hK δ hδ
  obtain ⟨w,_,hw⟩ := far h hK hδ
  obtain ⟨e,he,h₁⟩ := near h hl hK hδ one_pos
  exact ⟨l,l+2+w,e,w,h₁,hw _,by linarith only [he],by linarith only,fun _ hz => hz.1⟩

end Tangential.PowerTrial
