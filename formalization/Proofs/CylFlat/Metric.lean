module
public import Proofs.CylFlat.Clip

/-! The four metric perturbations are o(√h) on each fixed normal strip. -/
@[expose] public noncomputable section
namespace Tangential.CylFlat
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylLow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e : ℝ} {S : System c T M V} {X Y : H T}


open PhaseSeries

lemma sqrt_lim : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 0) :=
  by simpa using (continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

lemma pulse_small (d : Built g c A I₀) (R : ℝ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s : ℝ, |s| ≤ R → |pulse d.ξ 1 (√h*s)| ≤ e := by
  have hc := (pulse_smooth d.outer 1).continuous.continuousAt (x:=0)
  obtain ⟨r,hr,ht⟩ := Metric.continuousAt_iff.mp hc e he
  filter_upwards [(sqrt_lim.mul_const R).eventually (gt_mem_nhds (show 0*R < r by simpa using hr))]
    with h hh s hs
  have hi : dist (√h*s) 0 < r := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_lt hh
  simpa [Real.dist_eq,pulse] using (ht hi).le

lemma local_metric (d : Built g c A I₀) (R : ℝ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, ∀ p : Pt, |p.1| ≤ R →
      |met d h ρ p-1| ≤ e*√h ∧ |dx (met d h ρ) p| ≤ e*√h ∧ |dy (met d h ρ) p| ≤ e*√h := by
  obtain ⟨C,hC,hc⟩ := two_bounds (SectionCut.curvature_reg d.geo)
  obtain ⟨D,hD,hd⟩ := two_bounds (pulse_reg d)
  filter_upwards [pulse_small d R (div_pos he hC),Wall.Jet.small_one,
    sqrt_lim.eventually (ge_mem_nhds (show 0 < e/C/D by positivity))]
    with h hp hh hv ρ hr p hs
  have hu : |ρ*√h| ≤ √h := by
    rw [abs_of_nonneg (mul_nonneg hr.1 (sqrt_nonneg _))]
    exact mul_le_of_le_one_left (sqrt_nonneg _) hr.2
  have H {x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ e/C) : |ρ * √h * (x*y)| ≤ e*√h := by
    rw [abs_mul,abs_mul x y,mul_comm e]
    exact mul_le_mul hu ((mul_le_mul hx hy (abs_nonneg _) hC.le).trans_eq
      (mul_div_cancel₀ e hC.ne')) (by positivity) (sqrt_nonneg _)
  rw [met_eq d hh.1,add_sub_cancel_left,(derivatives d hh.1 ρ p).1,(derivatives d hh.1 ρ p).2]
  refine ⟨H (hc _).1 (hp _ hs),H (hc _).1 ?_,H ?_ (hp _ hs)⟩
  · rw [abs_mul,abs_of_nonneg (sqrt_nonneg h)]
    exact (mul_le_mul_of_nonneg_right (hd _).2 (sqrt_nonneg _)).trans
      ((le_div_iff₀' hD).mp hv)
  rw [abs_mul,abs_of_pos hh.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh.2).trans (hc _).2

lemma close (d : Built g c A I₀) (R : ℝ) (he : 0 < e) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, Close (met d h ρ) R (e*√h) := by
  filter_upwards [local_metric d R (show 0 < e/4 by positivity),nice d,d.valid]
    with h hf hm hv ρ hr p hs
  obtain ⟨h1,h2,h3⟩ := hf ρ hr p hs
  have hl := (hm ρ hr p).1
  have hp : 0 < met d h ρ p := by linarith
  have hh : 0 ≤ e*√h := by positivity
  refine ⟨by linarith only [h1,hh],?_,by linarith only [h2,hh],?_⟩
  · rw [show (met d h ρ p)⁻¹ - 1 = -(met d h ρ p - 1) / met d h ρ p by
      field_simp [hp.ne']; ring,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hh,h1,mul_le_mul_of_nonneg_left hl hh]
  rw [inv_y (met_smooth d hv.1 ρ).diff p hp.ne',abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hp),
    div_le_iff₀ (sq_pos_of_pos hp)]
  have hu : 1/4 ≤ met d h ρ p ^ 2 := by nlinarith only [hl,sq_nonneg (met d h ρ p-1/2)]
  linarith only [h3,mul_le_mul_of_nonneg_left hu hh]

end Tangential.CylFlat
