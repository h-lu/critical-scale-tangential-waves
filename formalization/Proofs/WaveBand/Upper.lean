module
public import Proofs.WaveDistinct.Exact
public import Proofs.Quantization.Fixed

/-! The rescaled upper trace and its first tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.WaveBand
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

def background (g : Geometry) (A : ℝ → Field) (h : ℝ) := g.trace (g.Bh A h)
def leading (g : Geometry) (c : Cells) (y : ℝ) := g.B₀ c.upper y 0

lemma trace_deriv (d : Built g c A I₀) (hf : ContDiffOn ℝ ∞ u g.closed) :
    ContDiff ℝ ∞ (g.trace u) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ContDiffAt.comp y ?_ d.geo.smooth.contDiffAt
  exact hf.contDiffAt (mem_of_superset (d.geo.isOpen.mem_nhds (d.geo.mem y)) subset_closure)

lemma error (d : Built g c A I₀) (i : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y,
      |iteratedDeriv i (background g A h - leading g c) y| ≤ C*h := by
  obtain ⟨f,hf,_,_,he⟩ := d.upper.2.2
  obtain ⟨C,hC,hb⟩ := he 0 i 0 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [Wall.small_iff.mp hb] with h hv y
  have hw := hv y 0 (by rw [abs_zero]; positivity)
  simpa only [mixed,iteratedDeriv_zero,Nat.zero_add,pow_one,mul_zero,Arc.tube_zero,
    Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,hf,abs_zero,exp_zero] using! hw

lemma bound (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y, |deriv (background g A h) y| ≤ C := by
  obtain ⟨f,hf,hs,hb,_⟩ := d.upper.2.2
  obtain ⟨K,hK,n,hu⟩ := hb 0 1 0
  obtain ⟨C,hC,he⟩ := error d 1
  have hl : ContDiff ℝ ∞ (leading g c) := by
    have hh := (hs 0).1.comp (f:=fun y => (y,0)) (by fun_prop : ContDiff ℝ ∞ (fun y : ℝ => (y,(0:ℝ))))
    rw [hf] at hh
    exact hh
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [Wall.Jet.small_one,he,upper_reg d] with h hh ht hw y
  have h₁ := ht y
  have hv : ContDiff ℝ ∞ (background g A h) := trace_deriv d hw
  rw [iteratedDeriv_one,deriv_sub (hv.differentiable (by simp) y)
    (hl.differentiable (by simp) y)] at h₁
  have h₂ : |deriv (leading g c) y| ≤ K := by
    simpa only [hf,mixed,iteratedDeriv_zero,iteratedDeriv_one,abs_zero,add_zero,one_pow,mul_one]
      using! hu y 0
  exact (abs_sub_abs_le_abs_sub _ _).trans h₁ |>.trans (mul_le_of_le_one_right hC.le hh.2)
    |> sub_le_iff_le_add.mp |>.trans (add_le_add le_rfl h₂)

lemma separation (d : Built g c A I₀) :
    ∃ μ > 0, ∀ y, leading g c y + μ ≤ twoThirds (g.κ y) * c.w₀ 0 := by
  obtain ⟨t,ht⟩ := d.geo.k_min
  have hn : c.lower 0 < 0 := d.act.lines.2.2.2.2.2.2.1
  refine ⟨twoThirds (g.κ t)*(-c.lower 0),mul_pos (twoThirds_pos (d.geo.pos _))
    (neg_pos.mpr hn),fun y => ?_⟩
  have he : twoThirds (g.κ t) ≤ twoThirds (g.κ y) :=
    Real.rpow_le_rpow (d.geo.pos t).le (ht _) (by norm_num)
  rw [leading,Geometry.B₀,mul_zero,Cells.w₀,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right he (neg_pos.mpr hn).le]

end Tangential.WaveBand
