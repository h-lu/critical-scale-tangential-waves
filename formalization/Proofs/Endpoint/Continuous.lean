module
public import Proofs.Interface.Derivative

/-! Continuity at the terminal action and the criterion for positive terminal frequency. -/
@[expose] public noncomputable section
namespace Tangential.Geometry.Admissible
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {c : Cells} {g : Geometry} {F : ℝ → Field} {P : Line}
variable (h : g.Admissible) (hc : ActionData c F P)
include h hc

lemma end_integrand {I : ℝ} (hi : I ∈ Icc 0 (g.Imax c)) :
    Continuous (fun y => g.K₀ c y I) := by
  apply h.third_cont.mul
  exact hc.k_cont.comp_continuous
    (h.continuous_j.comp (continuous_const.prodMk continuous_id)) (h.closed_action hc hi)

lemma end_limit : Tendsto (g.D₀ c) (𝓝[<] (g.Imax c)) (𝓝 (g.Dstar c)) := by
  have hi : ∀ᶠ I in 𝓝[<] (g.Imax c), I ∈ Icc 0 (g.Imax c) :=
    mem_of_superset (Ioo_mem_nhdsLT (h.imax_pos hc)) Ioo_subset_Icc_self
  let K := fun p : Pt => g.K₀ c p.2 p.1
  have ht : ContinuousOn K (Icc 0 (g.Imax c) ×ˢ Icc 0 g.ell) :=
    (h.third_cont.comp continuous_snd).continuousOn.mul
      (hc.k_cont.comp h.continuous_j.continuousOn (fun p hp => h.closed_action hc hp.1 _))
  obtain ⟨B,hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ht
  unfold Dstar D₀
  simp only [intervalIntegral.integral_of_le h.length.le]
  refine tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc 0 g.ell)) (F:=fun I y => K (I,y)) (f:=fun y => K (g.Imax c,y))
    (fun _ => B)
    (hi.mono fun I hI => (h.end_integrand hc hI).aestronglyMeasurable) ?_
    (integrable_const B) ?_
  · filter_upwards [hi] with I hI
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hb (I,y) ⟨hI,Ioc_subset_Icc_self hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have hi' : Tendsto id (𝓝[<] (g.Imax c)) (𝓝 (g.Imax c)) := nhdsWithin_le_nhds
  have hx : Tendsto (fun I => (I,y)) (𝓝[<] (g.Imax c))
      (𝓝[Icc 0 (g.Imax c) ×ˢ Icc 0 g.ell] (g.Imax c,y)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hi'.prodMk_nhds tendsto_const_nhds,
      hi.mono fun _ hI => ⟨hI,Ioc_subset_Icc_self hy⟩⟩
  exact (ht (g.Imax c,y) ⟨right_mem_Icc.mpr (h.imax_pos hc).le,Ioc_subset_Icc_self hy⟩).tendsto.comp hx

lemma end_nonneg (y : ℝ) : 0 ≤ g.K₀ c y (g.Imax c) := by
  have hj := h.closed_action hc (right_mem_Icc.mpr (h.imax_pos hc).le) y
  apply mul_nonneg (third_pos (h.pos y)).le
  rcases hj.2.eq_or_lt with he|hl
  · rw [he,hc.end_value]
  exact (hc.k_pos ⟨div_pos (h.imax_pos hc) (fourThirds_pos (h.pos y)),hl⟩).le

lemma end_criterion : 0 < g.Dstar c ↔ ∃ s t, g.κ s ≠ g.κ t := by
  constructor
  · intro hp
    by_contra! he
    have hz (y : ℝ) : g.K₀ c y (g.Imax c) = 0 := by
      rw [K₀,jy,h.minimum hc (t:=y) (fun t => (he y t).le),J,
        mul_div_cancel_right₀ _ (fourThirds_pos (h.pos y)).ne',hc.end_value,mul_zero]
    simp only [Dstar,D₀,hz,intervalIntegral.integral_zero,lt_self_iff_false] at hp
  rintro ⟨s,t,hst⟩
  obtain ⟨z,hz⟩ := h.k_min
  obtain ⟨u,hu⟩ : ∃ u, g.κ z < g.κ u := by
    by_contra! hn
    exact hst (((hn s).antisymm (hz s)).trans ((hz t).antisymm (hn t)))
  have hr := h.k_period.image_Icc h.length 0
  rw [zero_add] at hr
  obtain ⟨y,hy,he⟩ := hr.symm ▸ (mem_range_self (f:=g.κ) u)
  have hl : g.Imax c < g.J c y := by
    rw [h.minimum hc hz,J,J,he]
    exact mul_lt_mul_of_pos_left (fourThirds_strict (h.pos z) hu) hc.maximum_pos
  refine intervalIntegral.integral_pos h.length
    (h.end_integrand hc (right_mem_Icc.mpr (h.imax_pos hc).le)).continuousOn
    (fun y _ => h.end_nonneg hc y) ⟨y,hy,?_⟩
  exact mul_pos (third_pos (h.pos y)) (hc.k_pos ⟨div_pos (h.imax_pos hc)
    (fourThirds_pos (h.pos y)),(div_lt_iff₀ (fourThirds_pos (h.pos y))).mpr hl⟩)

end Tangential.Geometry.Admissible
