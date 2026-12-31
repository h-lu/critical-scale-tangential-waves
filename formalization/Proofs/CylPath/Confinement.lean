module
public import Proofs.CylPath.Crossing

/-! The unbounded part of the physical potential is uniform along the slope deformation. -/
@[expose] public noncomputable section
namespace Tangential.CylPath
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

def front (d : Built g c A I₀) (h ρ y s : ℝ) :=
  d.approx.extendedB g c A h (ρ,y,s,0)
def bg (d : Built g c A I₀) (h ρ : ℝ) : Field := fun x => front d h ρ (h*x.2) x.1
def wave (d : Built g c A I₀) (h ρ I δ : ℝ) : Field :=
  d.W h ∘ d.approx.longPoint h ρ I δ
def pot (d : Built g c A I₀) (h ρ I δ : ℝ) := d.approx.longPotential g c A h ρ I δ

lemma pot_eq (d : Built g c A I₀) (h ρ I δ : ℝ) (x : Pt) :
    pot d h ρ I δ x = 2*(bg d h ρ x - wave d h ρ I δ x) := rfl

lemma slope_max (hg : g.Admissible) {y₀ : ℝ} (ht : ∀ y, g.κ y ≤ g.κ y₀)
    (hr : ρ ∈ Icc (0:ℝ) 1) (y : ℝ) : g.slopePath ρ y ≤ g.κ y₀ := by
  have hb := intervalIntegral.integral_mono_on (μ:=volume) hg.length.le
    (hg.third_cont.intervalIntegrable _ _) (intervalIntegrable_const (c:=third (g.κ y₀)))
    (fun x _ => third_mono (hg.pos x) (ht x))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
  have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr.2)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (third_mono (hg.pos y) (ht y)) hr.1) hg.length.le
  have hv : (1-ρ)*(∫ v in (0:ℝ)..g.ell, third (g.κ v))/g.ell +
      ρ * third (g.κ y) ≤ third (g.κ y₀) := by
    rw [← le_sub_iff_add_le,div_le_iff₀ hg.length]
    linarith only [h₁,h₂]
  conv_rhs => rw [← third_cube (hg.pos y₀)]
  exact (Odd.strictMono_pow (by decide : Odd 3)).monotone hv

lemma line_bound (hc : c.Lines) {K : ℝ} (hk : 0 < K) :
    ∃ C > 0, ∀ k ∈ Ioc (0:ℝ) K, ∀ s,
      |twoThirds k * c.upper (third k * s) - k * (|s|)| ≤ C := by
  obtain ⟨B,hB⟩ := hc.isUpper.matched.2.2
  have hp := third_pos hk
  refine ⟨third K^2 * (|B|+1),by positivity,fun k h s => ?_⟩
  have he : k * |s| = twoThirds k * |third k * s| := by
    rw [abs_mul,abs_of_pos (third_pos h.1),← mul_assoc,← third_sq h.1,
      ← pow_succ,third_cube h.1]
  rw [he,← mul_sub,abs_mul,abs_of_pos (twoThirds_pos h.1),← third_sq h.1]
  exact mul_le_mul (pow_le_pow_left₀ (third_pos h.1).le (third_mono h.1 h.2) 2)
    ((hB _).trans ((le_abs_self _).trans (lt_add_one _).le)) (abs_nonneg _) (sq_nonneg _)

lemma front_bound (d : Built g c A I₀) (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) 1, ∀ y s,
      |front d h ρ y s - g.slopePath ρ y * (|s|)| ≤ C + a * |s| := by
  obtain ⟨m,hm⟩ := d.geo.k_max
  obtain ⟨B,hB,hb⟩ := line_bound d.act.lines (d.geo.pos m)
  obtain ⟨D,hD,hd⟩ := PhaseSeries.pulse_bound d.outer 0 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,PhaseSeries.pulse,pow_zero,mul_one] at hd
  obtain ⟨C,hC,hh⟩ := physical_bound d (div_pos ha hD)
  refine ⟨B+D*(C+B),by positivity,?_⟩
  filter_upwards [hh] with h hh ρ hr y s
  have hl := hb _ ⟨d.geo.slope_pos hr y,slope_max d.geo hm hr y⟩ s
  rw [front,Approximation.extendedB,add_sub_right_comm]
  refine (abs_add_le ..).trans ((add_le_add hl le_rfl).trans ?_)
  change B + |ρ * d.ξ (√h*s) * (g.Bh A h (g.tube y (h*s)) - g.B₀ c.upper y s)| ≤ _
  by_cases hs : |√h*s| ≤ 2
  · have hq := abs_sub_le (g.Bh A h (g.tube y (h*s))) (g.κ y * |s|) (g.B₀ c.upper y s)
    rw [abs_sub_comm (g.κ y * |s|)] at hq
    have hu := hq.trans (add_le_add (hh y s hs) (hb _ ⟨d.geo.pos y,hm y⟩ s))
    have hd' : |ρ*d.ξ (√h*s)| ≤ D := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (hd _)
    rw [abs_mul]
    apply le_trans (add_le_add le_rfl (mul_le_mul hd' hu (abs_nonneg _) hD.le))
    field_simp
    linarith
  rw [PhaseSeries.vanishes d.outer (le_of_not_ge hs),mul_zero,zero_mul,abs_zero]
  linarith only [mul_pos hD (add_pos hC hB),mul_nonneg ha.le (abs_nonneg s)]

lemma wave_bound (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ I, Path d h ρ I → ∀ δ x,
      |wave d h ρ I δ x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := (PhaseWindow.actualW d).base 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hh ρ I u δ x
  simpa only [PhaseBound.weight,zero_mul,Real.exp_zero,pow_zero,mul_one] using!
    hh _ (u.point δ x)

end Tangential.CylPath
