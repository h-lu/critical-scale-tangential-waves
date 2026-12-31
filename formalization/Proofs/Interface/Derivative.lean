module
public import Proofs.Interface.Range

/-! Differentiation of the physical phase integral on the full
half-open action interval. The germ at zero is two-sided. -/
public noncomputable section
namespace Tangential.Geometry.Admissible
open Set Filter MeasureTheory
open scoped ContDiff Topology
variable {c : Cells} {g : Geometry} {I : ℝ} {F : ℝ → Field} {P : Line}
variable (h : g.Admissible) (hc : ActionData c F P)
include h

lemma K_deriv (y : ℝ) (ha : AnalyticAt ℝ c.k (g.jy y I)) :
    HasDerivAt (g.K₀ c y) (deriv c.k (g.jy y I) / g.κ y) I := by
  have hd : HasDerivAt (g.jy y) (1/fourThirds (g.κ y)) I :=
    (hasDerivAt_id' I).div_const _
  have hp := h.pos y
  have ht := third_pos hp
  convert (ha.differentiableAt.hasDerivAt.comp I hd).const_mul (third (g.κ y)) using 1
  · rfl
  rw [fourThirds_eq hp]
  field_simp

lemma K_cont_at {y : ℝ} (ha : AnalyticAt ℝ c.k (g.jy y I)) :
    ContinuousAt (fun z => g.K₀ c z I) y :=
  h.third_cont.continuousAt.mul
    (ha.continuousAt.comp (f:=fun z => g.jy z I) (x:=y) ((h.continuous_j.comp (continuous_const.prodMk continuous_id)).continuousAt))

lemma K_deriv_cont {p : Pt} (ha : AnalyticAt ℝ c.k (g.jy p.2 p.1)) :
    ContinuousAt (fun q : Pt => deriv c.k (g.jy q.2 q.1) / g.κ q.2) p :=
  (ha.deriv.continuousAt.comp (f:=fun q : Pt => g.jy q.2 q.1) (x:=p) h.continuous_j.continuousAt).div
    (h.kappa.continuous.comp continuous_snd).continuousAt (h.pos p.2).ne'

include hc

lemma D_deriv (hi : I ∈ Ico 0 (g.Imax c)) : HasDerivAt (g.D₀ c)
    (∫ y in (0:ℝ)..g.ell, deriv c.k (g.jy y I) / g.κ y) I := by
  obtain ⟨a,b,hi',hs,ha⟩ := exists_Icc_mem_subset_of_mem_nhds (h.analytic_range hc hi)
  let K (t y : ℝ) := g.K₀ c y t
  let d (t y : ℝ) := deriv c.k (g.jy y t) / g.κ y
  have hd : ContinuousOn (fun p : Pt => d p.1 p.2) (Icc a b ×ˢ Icc 0 g.ell) :=
    fun p hp => (h.K_deriv_cont (p:=p) (ha hp.1 _ hp.2)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hk (t) (ht : t ∈ Icc a b) : ContinuousOn (K t) (Icc 0 g.ell) :=
    fun y hy => (h.K_cont_at (ha ht y hy)).continuousWithinAt
  have hdi : ContinuousOn (d I) (Icc 0 g.ell) := hd.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hi',hy⟩)
  have hu : uIoc 0 g.ell ⊆ Icc 0 g.ell := by rw [uIoc_of_le h.length.le]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=K) (F':=d) (a:=0) (b:=g.ell) (bound:=fun _ => B) hs ?_ ?_
    ((hdi.mono hu).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun y hy t ht => hB (t,y) ⟨ht,hu hy⟩) intervalIntegrable_const
    (Eventually.of_forall fun y hy t ht => h.K_deriv y (ha ht y (hu hy)))).2
  · filter_upwards [hs] with t ht
    exact ((hk _ ht).mono hu).aestronglyMeasurable measurableSet_uIoc
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.length.le]
  exact hk I hi'

omit h in
lemma D_zero : g.D₀ c 0 = g.D c := by
  simp only [D₀,D,K₀,jy,zero_div,hc.localLaw.value,mul_comm _ c.kStar,
    intervalIntegral.integral_const_mul]

lemma initial_D : HasDerivAt (g.D₀ c)
    (deriv c.k 0 * ∫ y in (0:ℝ)..g.ell, (g.κ y)⁻¹) 0 := by
  have hd := h.D_deriv hc (left_mem_Ico.mpr (h.imax_pos hc))
  simpa only [jy,zero_mul,div_eq_mul_inv,intervalIntegral.integral_const_mul] using hd

lemma initial_neg : deriv (g.D₀ c) 0 < 0 := by
  rw [(h.initial_D hc).deriv]
  apply mul_neg_of_neg_of_pos hc.localLaw.slope
  exact intervalIntegral.integral_pos h.length
    (h.kappa.continuous.inv₀ (fun y => (h.pos y).ne')).continuousOn
    (fun y _ => (inv_pos.mpr (h.pos y)).le)
    ⟨0,left_mem_Icc.mpr h.length.le,inv_pos.mpr (h.pos 0)⟩

end Tangential.Geometry.Admissible
