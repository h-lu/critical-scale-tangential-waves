module
public import Proofs.Sections.Cut

/-! A one-dimensional flux inequality on the half-line and on a
finite half-period, including the boundary at infinity. -/
@[expose] public noncomputable section
namespace Tangential.Sections
open Set Filter MeasureTheory
open scoped Topology
variable {S : Set ℝ} {f F G : Line}

def Ray (S : Set ℝ) : Prop := S = Ici 0 ∨ ∃ b : ℝ, 0 < b ∧ S = Icc 0 b

lemma Ray.zero (h : Ray S) : 0 ∈ S ∧ 0 ∉ interior S := by
  rcases h with rfl|⟨_,h,rfl⟩
  · simp
  simp [h.le]

lemma finite_flux {b : ℝ} (hb : 0 ≤ b) (hG : ContinuousOn G (Icc 0 b))
    (hc : ContinuousOn f (Ioo 0 b)) (hi : IntegrableOn f (Ioo 0 b))
    (hd : ∀ t ∈ Ioo 0 b, ∃ a, HasDerivAt G a t ∧ f t ≤ a) :
    (∫ t in (0:ℝ)..b, f t) ≤ G b - G 0 := by
  let H := fun x => G x - ∫ t in (0:ℝ)..x, f t
  have hh : ContinuousOn H (Icc 0 b) := by
    have hi' : IntegrableOn f (uIcc 0 b) := by
      rw [uIcc_of_le hb,integrableOn_Icc_iff_integrableOn_Ioo]; exact hi
    have hh := intervalIntegral.continuousOn_primitive_interval hi'
    rw [uIcc_of_le hb] at hh
    exact hG.sub hh
  have he : ∀ t ∈ interior (Icc 0 b), ∃ a, HasDerivAt H a t ∧ 0 ≤ a := by
    rw [interior_Icc]
    intro t ht
    obtain ⟨a,ha,hf⟩ := hd t ht
    have ht' : IntervalIntegrable f volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le,integrableOn_Icc_iff_integrableOn_Ioo]
      exact hi.mono_set (Ioo_subset_Ioo_right ht.2.le)
    have hg := intervalIntegral.integral_hasDerivAt_right ht'
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
    exact ⟨_,ha.fun_sub hg,sub_nonneg.mpr hf⟩
  have hm : MonotoneOn H (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hh
    · intro t ht
      obtain ⟨_,ha,_⟩ := he t ht
      exact ha.differentiableAt.differentiableWithinAt
    intro t ht
    obtain ⟨_,ha,hb⟩ := he t ht
    rwa [ha.deriv]
  have h := hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simp only [H,intervalIntegral.integral_same,sub_zero] at h
  linarith only [h]

lemma flux (hs : Ray S) (hG : ContinuousOn G S)
    (he : ∀ t ∈ S, t ∉ interior S → G t = 0)
    (hc : ContinuousOn f (interior S)) (hi : IntegrableOn f (interior S))
    (hd : ∀ t ∈ interior S, ∃ a, HasDerivAt G a t ∧ f t ≤ a)
    (ht : S = Ici 0 → Tendsto G atTop (𝓝 0)) :
    ∫ t in interior S, f t ≤ 0 := by
  have h0 := he 0 hs.zero.1 hs.zero.2
  rcases hs with rfl|⟨b,hb,rfl⟩
  · rw [interior_Ici] at hc hi hd ⊢
    refine le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
      (ht rfl) ?_
    filter_upwards [Ici_mem_atTop 0] with t ht
    have hh : Ioo 0 t ⊆ Ioi 0 := fun _ hx => hx.1
    simpa only [id_eq,h0,sub_zero] using finite_flux ht (hG.mono Icc_subset_Ici_self)
      (hc.mono hh) (hi.mono_set hh) (fun x hx => hd x (hh hx))
  rw [interior_Icc] at hc hi hd ⊢
  have hb' := he b (right_mem_Icc.mpr hb.le) (by simp)
  have hh := finite_flux hb.le hG hc hi hd
  rwa [intervalIntegral.integral_of_le hb.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,hb',h0,
    sub_zero] at hh

lemma dom_zero {α : Type*} {l : Filter α} {g h : α → ℝ} (hf : Tendsto g l (𝓝 0))
    (hh : ∀ᶠ t in l, |h t| ≤ |g t|) : Tendsto h l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hh hf

lemma flux_product (hs : Ray S) {w f' : Line}
    (hf : Continuous f) (hf' : Continuous f')
    (he : ∀ t ∈ S, t ∉ interior S → f t = 0)
    (hd : ∀ t ∈ interior S, HasDerivAt f (f' t) t)
    (hi : IntegrableOn f (interior S)) (hi' : IntegrableOn f' (interior S))
    (hw : ∀ t ∈ S, w t ∈ Icc (0:ℝ) 1)
    (hdw : ∀ t ∈ interior S, ∃ a, HasDerivAt w a t ∧ 0 ≤ a * f t) :
    ∫ t in interior S, w t*f' t ≤ 0 := by
  have hm (t) (ht : t ∈ S) : |w t*f t| ≤ |f t| := by
    rw [abs_mul,abs_of_nonneg (hw t ht).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw t ht).2
  have hc : ContinuousOn w (interior S) := by
    intro t ht
    obtain ⟨_,ha,_⟩ := hdw t ht
    exact ha.continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun t => w t*f t) S := by
    intro t ht
    by_cases ht' : t ∈ interior S
    · exact ((hc.continuousAt (isOpen_interior.mem_nhds ht')).mul
        hf.continuousAt).continuousWithinAt
    rw [ContinuousWithinAt,he _ ht ht',mul_zero]
    have hh := hf.continuousWithinAt (s := S) (x := t)
    rw [ContinuousWithinAt,he _ ht ht'] at hh
    exact dom_zero hh (eventually_mem_nhdsWithin.mono hm)
  have hc' := hc.mul (hf'.continuousOn)
  have hmeas : MeasurableSet (interior S) := isOpen_interior.measurableSet
  refine flux hs hg (fun t ht he' => by rw [he _ ht he',mul_zero]) hc' ?_ ?_ ?_
  · refine Integrable.mono hi' (hc'.aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_restrict_mem hmeas] with t ht
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw t (interior_subset ht)).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw t (interior_subset ht)).2
  · intro t ht
    obtain ⟨_,ha,hn⟩ := hdw t ht
    exact ⟨_,ha.fun_mul (hd t ht),le_add_of_nonneg_left hn⟩
  rintro rfl
  rw [interior_Ici] at hi hi' hd
  exact dom_zero (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi' hi)
    (eventually_atTop.2 ⟨0,fun t ht => hm t ht⟩)


lemma wronskian (hs : Ray S) {p q p' q' p'' q'' : Line} {J : Set ℝ}
    (hp : ∀ x, HasDerivAt p (p' x) x) (hq : ∀ x, HasDerivAt q (q' x) x)
    (hp' : ∀ x, HasDerivAt p' (p'' x) x) (hq' : ∀ x, HasDerivAt q' (q'' x) x)
    (hp'' : Continuous p'') (hq'' : Continuous q'')
    (he : ∀ t ∈ S, t ∉ interior S → p t*q' t - q t*p' t = 0)
    (hj : ∀ t ∈ interior S, p t ≠ q t → J ∈ 𝓝 t ∨ Jᶜ ∈ 𝓝 t)
    (hn : ∀ t ∈ S, 0 ≤ p t ∧ 0 ≤ q t) (hpos : ∀ t ∈ interior S, 0 < q t)
    (hi : IntegrableOn (fun t => p t*q' t - q t*p' t) (interior S))
    (hi' : IntegrableOn (fun t => p t*q'' t - q t*p'' t) (interior S)) :
    ∫ t in interior S, cut J p q t * (p t*q'' t - q t*p'' t) ≤ 0 := by
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have cp' : Continuous p' := continuous_iff_continuousAt.mpr fun t => (hp' t).continuousAt
  have cq' : Continuous q' := continuous_iff_continuousAt.mpr fun t => (hq' t).continuousAt
  refine flux_product hs ((cp.mul cq').sub (cq.mul cp')) ((cp.mul hq'').sub (cq.mul hp'')) he
    ?_ hi hi' (fun t ht => cut_bounds _ (hn _ ht).1 (hn _ ht).2)
    (fun t ht => deriv_cut (hp _) (hq _) (hpos t ht) (hj t ht))
  intro t _
  convert ((hp t).fun_mul (hq' t)).fun_sub ((hq t).fun_mul (hp' t)) using 1
  ring

end Tangential.Sections
