module
public import Proofs.Rank.Table
public import Proofs.Rank.Hull
public import Proofs.MixtureFull

/-! Integration over the original real rate measure. The unused mass has
zero perturbation and cone parameter 3/2. -/
public noncomputable section
namespace Tangential.Rank
open Set MeasureTheory Filter
variable {c : Cells} {u : LineJet} {f : Line} {μ : Measure ℝ}

lemma mixture_pairing (hu : Weighted u) (h : GaussianMoments f μ) :
    Integrable (fun t => pairing (gaussian t) u) μ ∧
    (∫ t, pairing (gaussian t) u ∂μ) = pairing f u := by
  let := h.finite
  let g := fun s t => gaussian t s * u.1 s^2
  have hi : Integrable (Function.uncurry g) (volume.prod μ) := by
    have hm : AEStronglyMeasurable (fun x : Pt => u.1 x.1^2) (volume.prod μ) :=
      hu.sq.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hc : Continuous (fun x : Pt => gaussian x.2 x.1) := by unfold gaussian; fun_prop
    refine (hu.sq.mul_prod (integrable_const (1:ℝ))).mono' (hc.aestronglyMeasurable.mul hm) ?_
    have ha : ∀ᵐ x : Pt ∂volume.prod μ, 0 ≤ x.2 := Measure.quasiMeasurePreserving_snd.ae h.ae
    filter_upwards [ha] with x hx
    change ‖gaussian x.2 x.1*u.1 x.1^2‖ ≤ u.1 x.1^2*1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussian_pos _ _).le (sq_nonneg _)),mul_comm]
    exact mul_le_mul_of_nonneg_left (gaussian_le_one hx _) (sq_nonneg _)
  refine ⟨hi.integral_prod_right,?_⟩
  calc
    _ = ∫ s, ∫ t, g s t ∂μ := (integral_integral_swap hi).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change (∫ t, gaussian t s * u.1 s^2 ∂μ) = f s * u.1 s^2
      rw [integral_mul_const,h.mass]

lemma sample_pairing {t : ℝ} (ht : 0 < budget t) (u : LineJet) :
    pairing (sample t) u * budget t = pairing (gaussian t) u := by
  unfold pairing sample
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div,div_mul_cancel₀ _ ht.ne']

lemma averaged (hc : c.Lines) (h : GaussianMoments f μ)
    (hi : Integrable budget μ) (hb : (∫ t, budget t ∂μ) ≤ 1) : ∃ z, Hull c f z := by
  let := h.finite
  obtain ⟨hp,h0,γ,_,hm,ht⟩ := extremes hc
  have hg : Integrable (fun t => γ t * budget t) μ := by
    apply hi.bdd_mul (c := 3/2) hm.aestronglyMeasurable
    filter_upwards [h.ae] with t hx
    obtain ⟨h₁,h₂⟩ := (ht t hx).1
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ γ t)]
    exact h₂
  refine ⟨(∫ t, γ t*budget t ∂μ) + (1-(∫ t, budget t ∂μ))*(3/2),?_⟩
  intro u hu a b r ha
  have hz : 0 ≤ b+r*(3/2) := by simpa [pairing] using ha 0 (3/2) zero_nice h0
  obtain ⟨hj,he⟩ := mixture_pairing hu h
  have hl : (∫ t, a*pairing (gaussian t) u ∂μ) ≤
      ∫ t, b*budget t+r*(γ t*budget t) ∂μ := by
    apply integral_mono_ae (hj.const_mul _) ((hi.const_mul _).add (hg.const_mul _))
    filter_upwards [h.ae] with t hx
    have hs := ha (sample t) (γ t) (nice_gauss t _ hx (hp t hx)) (ht t hx)
    rw [← sample_pairing (hp t hx)]
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right hs (hp t hx).le]
  rw [integral_const_mul,he,integral_add (hi.const_mul _) (hg.const_mul _),
    integral_const_mul,integral_const_mul] at hl
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hb) hz]

lemma hull_section (hc : c.Lines) (h : c.Section f) : Nice f ∧ ∃ z, Hull c f z := by
  obtain ⟨w,hw,y,hy⟩ := h
  rw [show f = fun x => w (x,y) from funext hy]
  obtain ⟨μ,hh⟩ := hw.moments hc y
  obtain ⟨M,hM⟩ := hw.1
  exact ⟨⟨hw.2.1.continuous.comp (continuous_id.prodMk continuous_const),
    M,fun s => hM (s,y) (mem_univ _)⟩,averaged hc hh hh.budget_eq.1 (hw.budget_le hc hh)⟩

end Tangential.Rank
