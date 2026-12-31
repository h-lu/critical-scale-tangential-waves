module
public import Proofs.WaveSignal.Rotation

/-! Both extremum counts, uniformly down to the power cutoff after subtraction, and on positive bands before subtraction. -/
@[expose] public noncomputable section
namespace Tangential.WaveSignal
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveTrial WaveParam CylPath PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {φ : Profile} {F G : ℝ → Profile}
  {f : Line} {u v : Field} {i j : ℕ}

theorem count (d : Built g c A I₀) (hP : 0 < P) (hL : 0 < L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ b : Bool, weight b I ≤ L*√(2*I) →
        Maxima (observed d b h I δ) g.ell n ∧ Minima (observed d b h I δ) g.ell n := by
  obtain ⟨C,hC,hc⟩ := comparison d hP
  obtain ⟨a,_,ha,_,hk⟩ := d.margins
  obtain ⟨B,hB,hb⟩ := ready d hP
  obtain ⟨μ,hμ,hm⟩ := WaveShape.margin d
  have hv := lt_min ha (pow_pos ha 2)
  filter_upwards [hc,hk,hb,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos (mul_pos hv hμ) (mul_pos hC hL)))]
    with h hd hu hz hh n I hr δ hδ b hw
  have z := hz n I hr δ hδ
  have hp := z.path.pos
  have hi := (Real.rpow_pos_of_pos hp P).trans_le z.low
  apply counted z.path δ (observed_smooth z b hB) (observed_per d b h I δ)
  intro t
  apply rotated hm hμ ha ⟨hi,z.path.act.2⟩
    (hu (1,h*t,I) ⟨z.path.slope,z.path.act⟩).1.1 _ (hd n I hr δ hδ t b)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (mul_pos hC hp).le)
  have he := (lt_div_iff₀ (mul_pos hC hL)).mp hh
  linarith only [mul_lt_mul_of_pos_right he (Real.sqrt_pos.mpr (mul_pos two_pos hi))]

theorem centered (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I → ∀ δ,
      (waves d).Critical g A h n I δ →
      Maxima (g.trace ((waves d).w h n I δ - (waves d).p.ref h)) g.ell n ∧
      Minima (g.trace ((waves d).w h n I δ - (waves d).p.ref h)) g.ell n := by
  filter_upwards [count d hP one_pos] with h he n I hr δ hd
  exact he n I hr δ hd true (by simp [weight])

theorem raw (d : Built g c A I₀) (hP : 0 < P) (ha : 0 < a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I → a ≤ I → ∀ δ,
      (waves d).Critical g A h n I δ →
      Maxima (g.trace ((waves d).w h n I δ)) g.ell n ∧
      Minima (g.trace ((waves d).w h n I δ)) g.ell n := by
  have hv := Real.sqrt_pos.mpr (mul_pos two_pos ha)
  filter_upwards [count d hP (inv_pos.mpr hv)] with h he n I hr hi δ hd
  refine he n I hr δ hd false ?_
  rw [weight,ite_eq_right (by decide),← div_eq_inv_mul,one_le_div hv]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi zero_le_two)

end Tangential.WaveSignal
