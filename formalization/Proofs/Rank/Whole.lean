module
public import Proofs.Rank.Combine
public import Proofs.Spectrum.Weak

/-! Passage from the two half-lines to the specified weak even domain.
The two derivatives need not be identified pointwise at the origin. -/
public noncomputable section
namespace Tangential.Rank
open MeasureTheory Set Filter

variable {v d p g : Line} {c : Cells} {i : Input} {u : LineJet}

lemma representative (h : LineDomain univ u) (he : ∀ᵐ x, u.1 (-x) = u.1 x) :
    ∃ v, Path v u.2 ∧ u.1 =ᵐ[volume] v ∧ ∀ x, v (-x) = v x := by
  simp only [LineDomain,Measure.restrict_univ,integrableOn_univ,subset_univ,true_implies] at h
  have h1 := h.1.locallyIntegrable (by norm_num)
  have h2 := h.2.1.locallyIntegrable (by norm_num)
  have hw : LineForm.Weak u.1 u.2 := by
    apply (LineForm.weak_iff h1 h2).mpr
    intro φ
    have hh := h.2.2.2 φ.1 φ.2.1 φ.2.2
    simp only [mul_comm (deriv φ.1 _),mul_comm (φ.1 _)]
    linarith only [hh]
  obtain ⟨k,hk⟩ := hw.exists_ae_eq_add_intervalIntegral_top 0
  let v : Line := fun x => k+∫ t in (0:ℝ)..x, u.2 t
  have hi (x y : ℝ) : IntervalIntegrable u.2 volume x y :=
    intervalIntegrable_iff.mpr ((h2.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hv : Continuous v := continuous_const.add (intervalIntegral.continuous_primitive hi 0)
  refine ⟨v,⟨hv,h.2.1,?_⟩,hk,?_⟩
  · intro a b
    unfold v
    rw [add_sub_add_left_eq_sub,eq_sub_iff_add_eq,add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
  · have hh : (fun x => v (-x)) =ᵐ[volume] v := by
      have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      filter_upwards [hp.ae hk,hk,he] with x h3 h4 h5
      exact h3.symm.trans (h5.trans h4)
    exact congrFun ((Continuous.ae_eq_iff_eq volume (hv.comp continuous_neg) hv).mp hh)

lemma Admissible.neg (h : Admissible v d p) (hv : ∀ x, v (-x) = v x) :
    Admissible v (fun x => -d (-x)) p := by
  refine ⟨⟨h.cont,(h.der.comp_measurePreserving (Measure.measurePreserving_neg _)).neg,?_⟩,
    h.mass,h.weight⟩
  intro a b
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg,h.diff,hv,hv]
  ring

lemma Admissible.full (h : Admissible v d (cost c.V g i.param)) (hc : c.Lines)
    (hg : ∀ x, g x ≤ i.amp * gaussian i.rate x) (hev : ∀ x, v (-x) = v x)
    (heg : ∀ x, g (-x) = g x)
    (hi : i.param ∈ Icc (1/20:ℝ) (3/2)) (hr : check i = true) :
    0 ≤ (∫ x, energy v d (cost c.V g i.param) x) +
      (i.param+κCone)^2*(∫ x, v x*eGauss x)^2 := by
  have h1 := h.half hc hg hi hr
  have h2 := (h.neg hev).half hc hg hi hr
  let f := energy v d (cost c.V g i.param)
  have hn : energy v (fun x => -d (-x)) (cost c.V g i.param) = fun x => f (-x) := by
    ext x
    simp [f,energy,cost,hev,heg,hc.V_even.even]
  rw [hn,integral_comp_neg_Ioi,neg_zero] at h2
  have hes : (∫ x, f x) = (∫ x in Iic 0, f x)+(∫ x in Ioi 0, f x) := by
    rw [← setIntegral_univ,← Iic_union_Ioi (a := (0:ℝ)),setIntegral_union
      (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h.int.integrableOn h.int.integrableOn]
  have hw : (∫ x, v x*eGauss x) = 2*(∫ x in Ioi 0, pair v x)/Real.sqrt (2*B) := by
    rw [← even_integral h.prod (by intro x; simp [pair,hev,E_symm]),← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [eGauss,E_norm,pair]; ring
  rw [hes,hw,div_pow,Real.sq_sqrt (mul_nonneg (by norm_num) B_pos.le)]
  change 0 ≤ (∫ x in Ioi 0, f x) + _ at h1
  rw [show (i.param+κCone)^2*((2*(∫ x in Ioi 0, pair v x))^2/(2*B)) =
    2*((i.param+κCone)^2/B*(∫ x in Ioi 0, pair v x)^2) by ring]
  linarith only [h1,h2]

end Tangential.Rank
