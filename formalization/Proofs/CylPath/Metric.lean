module
public import Proofs.CylPath.Orbit

/-! Uniform smallness of the metric and its first derivatives in the fast variables. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhaseSeries SectionBlend CylStrip

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

def met (d : Built g c A I₀) (h ρ : ℝ) := d.approx.longMetric g h ρ

lemma met_eq (d : Built g c A I₀) (hh : 0 < h) (ρ : ℝ) (x : Pt) :
    met d h ρ x = 1 + (ρ * √h) *
      (g.curvature (h*x.2) * pulse d.ξ 1 (√h*x.1)) := by
  simp only [met,Approximation.longMetric,Approximation.metric,Built.approx,pulse,pow_one]
  linear_combination -ρ * g.curvature (h*x.2) * x.1 * d.ξ (√h*x.1) * Real.sq_sqrt hh.le

lemma met_smooth (d : Built g c A I₀) (hh : 0 < h) (ρ : ℝ) :
    Smooth (g.ell/h) (met d h ρ) := by
  constructor
  · rw [show met d h ρ = _ from funext (met_eq d hh ρ)]
    have hc := (SectionCut.curvature_reg d.geo).smooth
    have hp := pulse_smooth d.outer 1
    exact contDiff_const.add (contDiff_const.mul ((hc.comp (contDiff_const.mul contDiff_snd)).mul
      (hp.comp (contDiff_const.mul contDiff_fst))))
  funext p
  rw [shift,met_eq d hh,met_eq d hh]
  simp only [slide g hh,d.geo.frame.curvature_period _]

lemma pulse_reg (d : Built g c A I₀) : RegularLine (pulse d.ξ 1) := by
  apply regular_off (R:=2) (pulse_smooth d.outer 1)
  intro x hx
  have h : 2 < |x| := lt_of_not_ge fun hh => hx (abs_le.mp hh)
  refine ⟨0,by simp,?_⟩
  filter_upwards [continuous_abs.continuousAt (x:=x) (lt_mem_nhds h)] with y hy
  exact mul_eq_zero_of_left (vanishes d.outer (le_of_lt hy)) _

lemma two_bounds {f : Line} (hf : RegularLine f) :
    ∃ C > 0, ∀ x, |f x| ≤ C ∧ |deriv f x| ≤ C := by
  obtain ⟨A,hA,ha⟩ := hf.bounds 0
  obtain ⟨B,hB,hb⟩ := hf.bounds 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at ha hb
  exact ⟨max A B,lt_max_of_lt_left hA,fun x =>
    ⟨(ha x).trans (le_max_left ..),(hb x).trans (le_max_right ..)⟩⟩

lemma derivatives (d : Built g c A I₀) (hh : 0 < h) (ρ : ℝ) (x : Pt) :
    dx (met d h ρ) x = ρ * √h * (g.curvature (h*x.2) *
      (deriv (pulse d.ξ 1) (√h*x.1) * √h)) ∧
    dy (met d h ρ) x = ρ * √h * ((deriv g.curvature (h*x.2) * h) *
      pulse d.ξ 1 (√h*x.1)) := by
  have hp := (pulse_smooth d.outer 1).differentiable (by simp)
  have hc := (SectionCut.curvature_reg d.geo).smooth.differentiable (by simp)
  rw [show met d h ρ = _ from funext (met_eq d hh ρ)]
  constructor
  · have he := (((((hp (√h*x.1)).hasDerivAt.comp x.1
      ((hasDerivAt_id' x.1).const_mul (√h))).const_mul (g.curvature (h*x.2))).const_mul
        (ρ*√h)).const_add 1)
    rw [mul_one] at he
    exact he.deriv
  have he := (((((hc (h*x.2)).hasDerivAt.comp x.2
    ((hasDerivAt_id' x.2).const_mul h)).mul_const (pulse d.ξ 1 (√h*x.1))).const_mul
      (ρ*√h)).const_add 1)
  rw [mul_one] at he
  exact he.deriv

lemma close (d : Built g c A I₀) (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, ∀ x,
      |met d h ρ x - 1| ≤ r ∧ |dx (met d h ρ) x| ≤ r ∧ |dy (met d h ρ) x| ≤ r := by
  obtain ⟨C,hC,hc⟩ := two_bounds (SectionCut.curvature_reg d.geo)
  obtain ⟨D,hD,hd⟩ := two_bounds (pulse_reg d)
  have ht : Tendsto (fun h : ℝ => √h * (C*D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).mul_const (C*D)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [d.valid,ht.eventually (ge_mem_nhds hr)] with h hv hb ρ hρ x
  have hs : √h ≤ 1 := Real.sqrt_le_one.mpr hv.2.1
  have hl : |ρ * √h| ≤ √h := by
    rw [abs_of_nonneg (mul_nonneg hρ.1 (sqrt_nonneg h))]
    exact mul_le_of_le_one_left (sqrt_nonneg _) hρ.2
  have H {x y : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) : |ρ * √h * (x*y)| ≤ r := by
    rw [abs_mul,abs_mul x y]
    exact (mul_le_mul hl (mul_le_mul hx hy (abs_nonneg _) hC.le)
      (by positivity) (sqrt_nonneg _)).trans hb
  rw [met_eq d hv.1,add_sub_cancel_left,(derivatives d hv.1 ρ x).1,(derivatives d hv.1 ρ x).2]
  refine ⟨H (hc _).1 (hd _).1,H (hc _).1 ?_,H ?_ (hd _).1⟩
  · rw [abs_mul,abs_of_nonneg (sqrt_nonneg h)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs).trans (hd _).2
  rw [abs_mul,abs_of_pos hv.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv.2.1).trans (hc _).2

end Tangential.CylPath
