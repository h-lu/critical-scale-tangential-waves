module
public import Proofs.NeumannGap.Half

/-! The even extension has the odd extension of the weak derivative. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

open TauCeti
variable {u : LineJet} {g : Line} {R s : ℝ}

lemma od_integral (g : Line) (s : ℝ) :
    (∫ x in (0:ℝ)..-s, od g x) = ∫ x in (0:ℝ)..s, od g x := by
  have h := intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=s) (od g)
  simp only [od_neg,neg_zero,intervalIntegral.integral_neg] at h
  rw [intervalIntegral.integral_symm,← h,neg_neg]

lemma od_restrict (g : Line) (hs : 0 ≤ s) :
    (∫ x in (0:ℝ)..s, od g x) = ∫ x in (0:ℝ)..s, g x := by
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hs]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => od_pos g hx.1)

lemma reflected (h : LineDomain ray u) (R : ℝ) :
    ∃ c, ev u.1 =ᵐ[volume.restrict (Ioo (-R) R)] fun t =>
      c + ∫ s in (0:ℝ)..t, od u.2 s := by
  obtain ⟨c,hc⟩ := primitive h R
  have hh := (ae_restrict_iff' measurableSet_Ioo).mp hc
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hh
  refine ⟨c,(ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [hh,hn,show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x h₁ h₂ hx
  intro ht
  rcases hx.lt_or_gt with hx|hx
  · have hp : 0 < -x := neg_pos.mpr hx
    rw [← ev_neg,ev_pos _ hp,← od_integral,od_restrict _ hp.le]
    exact h₂ ⟨hp,by linarith [ht.1]⟩
  rw [ev_pos _ hx,od_restrict _ hx.le]
  exact h₁ ⟨hx,ht.2⟩

lemma weak_fold (h : LineDomain ray u) : Weak (ev u.1) (od u.2) := by
  have ha := (both h.1).1.locallyIntegrable (by norm_num)
  have hb := (both h.2.1).2.locallyIntegrable (by norm_num)
  refine (weak_iff ha hb).mpr fun φ => ?_
  obtain ⟨r,hr⟩ := φ.2.2.isCompact.isBounded.subset_closedBall (0:ℝ)
  let R := |r|+1
  have hp : 0 < R := by unfold R; positivity
  have ht : tsupport φ.1 ⊆ Ioo (-R) R := by
    intro t h
    have hh := Metric.mem_closedBall.mp (hr h)
    rw [dist_zero_right,Real.norm_eq_abs] at hh
    exact abs_lt.mp (hh.trans_lt (lt_of_le_of_lt (le_abs_self r) (lt_add_one _)))
  have hw := (hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral
    (hb.locallyIntegrableOn (Ioo (-R) R)) (t₀:=0) ⟨neg_lt_zero.mpr hp,hp⟩).mpr (reflected h R)
  have hh := (hasWeakLineDerivOn_iff (ha.locallyIntegrableOn (Ioo (-R) R))
    (hb.locallyIntegrableOn (Ioo (-R) R)) (Ω:=⟨Ioo (-R) R,isOpen_Ioo⟩)).mp hw
  simpa only [lineDeriv_one,smul_eq_mul] using hh φ.1 φ.2.1 φ.2.2 ht

end Tangential.NeumannGap

