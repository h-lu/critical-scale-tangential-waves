module
public import Proofs.Endpoint.Derivative
public import Proofs.Endpoint.Window
public import Proofs.Endpoint.Minima

/-! Splitting the periodic integral into disjoint neighborhoods and a uniformly bounded remainder. -/
@[expose] public noncomputable section
namespace Tangential.PulseEnd
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {J G : Line} {m r L : ℝ} {Y : Finset ℝ}

lemma Centers.integral (hy : Centers J m L Y) (hs : Separated L Y r)
    (hp : Function.Periodic G L) (hg : Continuous G) :
    (∫ y in (0:ℝ)..L, G y) = (∑ z ∈ Y, ∫ y in Metric.ball z r, G y)
      + ∫ y in outside L Y r, G y := by
  have he := hp.intervalIntegral_add_eq 0 (-r)
  rw [zero_add] at he
  have hl := hs.pos.trans hs.small
  have hi : IntegrableOn G (Icc (-r) (-r+L)) := hg.integrableOn_Icc
  have hd := hy.subset hs
  have ha := integral_biUnion_finset (s:=fun z => Metric.ball z r) Y
    (fun _ _ => measurableSet_ball) hs.disj (fun z hz => hi.mono_set
      ((subset_biUnion_of_mem hz).trans hd))
  rw [he,intervalIntegral.integral_of_le (by linarith : -r ≤ -r+L),
    ← integral_Icc_eq_integral_Ioc,← ha]
  change _ = (∫ y in disks Y r, G y) + ∫ y in outside L Y r, G y
  rw [outside,← setIntegral_union (disjoint_sdiff_right) (outside_compact L Y r).measurableSet
    (hi.mono_set hd) (hi.mono_set sdiff_subset),union_sdiff_cancel hd]

variable {c : Cells} {g : Geometry} {F : ℝ → Field} {P : Line}
variable (h : g.Admissible) (hc : ActionData c F P)
include h hc

lemma exterior_integral {S : Set ℝ} (hk : IsCompact S)
    (hm : ∀ z ∈ S, g.J c z ≠ g.Imax c) :
    Tendsto (fun I => weight (g.Imax c-I) * ∫ y in S, density g c I y)
      (𝓝[<] (g.Imax c)) (𝓝 0) := by
  have hd (I : ℝ) (hi : I ∈ Icc 0 (g.Imax c)) (z : ℝ) (hz : z ∈ S) :
      g.jy z I ∈ Ico 0 c.jMax := by
    have hl := lt_of_le_of_ne (h.imax_le hc z) (hm z hz).symm
    exact ⟨(h.closed_action hc hi z).1,(div_lt_iff₀ (fourThirds_pos (h.pos z))).mpr
      (hi.2.trans_lt hl)⟩
  have hu : ContinuousOn (fun p : Pt => density g c p.1 p.2) (Icc 0 (g.Imax c) ×ˢ S) :=
    fun p hp => (h.K_deriv_cont (p:=p) (hc.k_analytic _ (hd _ hp.1 _ hp.2))).neg.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hu
  have hl : Tendsto (fun I => ∫ y in S, density g c I y) (𝓝[<] (g.Imax c))
      (𝓝 (∫ y in S, density g c (g.Imax c) y)) := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hk.measure_lt_top (μ:=volume)⟩
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      ((regular h hc).mono fun I hi => hi.1.aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [Ioo_mem_nhdsLT (h.imax_pos hc)] with I hi
      filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
      exact hB (I,z) ⟨Ioo_subset_Icc_self hi,hz⟩
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    have he := h.K_deriv_cont (p:=(g.Imax c,z)) (hc.k_analytic _
      (hd _ (right_mem_Icc.mpr (h.imax_pos hc).le) _ hz))
    have hi : Tendsto id (𝓝[<] (g.Imax c)) (𝓝 (g.Imax c)) := nhdsWithin_le_nhds
    exact he.neg.tendsto.comp (hi.prodMk_nhds tendsto_const_nhds)
  have hh := ((weight_limit.comp (distance_limit (g.Imax c))).mono_right nhdsWithin_le_nhds).mul hl
  rw [zero_mul] at hh
  exact hh

def constant (g : Geometry) (c : Cells) (Y : Finset ℝ) :=
  2*π^2*c.μ * ∑ y ∈ Y, third (g.κ y) / √(coeff (g.J c) y)

lemma asymptotic (hy : Centers (g.J c) (g.Imax c) g.ell Y)
    (hp : ∀ z, g.J c z = g.Imax c → 0 < coeff (g.J c) z) :
    Tendsto (fun I => weight (g.Imax c-I) * (-deriv (g.D₀ c) I)) (𝓝[<] (g.Imax c))
      (𝓝 (constant g c Y)) := by
  have hl : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ Y,
      Tendsto (fun I => weight (g.Imax c-I) * ∫ y in Metric.ball z r, density g c I y)
        (𝓝[<] (g.Imax c)) (𝓝 (amplitude g c z * (π / √(coeff (g.J c) z)))) := by
    apply (eventually_all_finset Y).mpr
    intro z hz
    have he := ((hy _).mp hz).2
    exact (local_law h hc he).contribution (hp _ he)
  obtain ⟨r,hs,hr⟩ := ((hy.separated h.length).and hl).exists
  have he := exterior_integral h hc (outside_compact g.ell Y r)
    (fun _ hz => hy.exterior hs (h.J_period c) hz)
  have hh := (tendsto_finsetSum Y hr).add he
  have hc' : (∑ z ∈ Y, amplitude g c z * (π / √(coeff (g.J c) z))) = constant g c Y := by
    rw [constant,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by unfold amplitude tau; ring
  rw [add_zero,hc'] at hh
  refine hh.congr' ?_
  filter_upwards [slope h hc,regular h hc] with I hi hg
  rw [hi,hy.integral hs (periodic h c I) hg.1,mul_add,Finset.mul_sum]

lemma constant_pos (hy : Centers (g.J c) (g.Imax c) g.ell Y)
    (hp : ∀ z, g.J c z = g.Imax c → 0 < coeff (g.J c) z) :
    0 < constant g c Y := by
  obtain ⟨z,hz⟩ := h.k_min
  have hu := hy.nonempty h.length (h.J_period c) ⟨z,(h.minimum hc hz).symm⟩
  exact mul_pos (mul_pos (mul_pos zero_lt_two (pow_pos pi_pos _)) hc.lines.mu_pos)
    (Finset.sum_pos (fun y hY => div_pos (third_pos (h.pos y))
      (sqrt_pos.mpr (hp _ ((hy _).mp hY).2))) hu)

end Tangential.PulseEnd
