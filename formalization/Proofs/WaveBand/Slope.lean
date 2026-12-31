module
public import Proofs.WaveBand.Sign

/-! A lower bound on a physical tangential derivative on every fixed positive action interval. -/
@[expose] public noncomputable section
namespace Tangential.WaveBand
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma trace_eq (d : Built g c A I₀) (hh : 0 < h) (n : ℕ) (I δ : ℝ) :
    g.trace ((waves d).u A h n I δ - g.m) =
      h • (background g A h - observed d false h I δ) := by
  funext y
  change (A h (g.γ y)-h*corrected d h I δ (g.γ y)) - (g.p (g.γ y) + |g.q (g.γ y)|) =
    h * ((A h (g.γ y) - g.p (g.γ y))/h - corrected d h I δ (g.γ y))
  rw [d.geo.vanishes,abs_zero,mul_sub,mul_div_cancel₀ _ hh.ne']
  ring

lemma trace_velocity (z : Ready d P C h I δ n) (hC : 0 < C)
    (hv : ContDiffOn ℝ ∞ (g.Bh A h) g.closed) (t : ℝ) :
    deriv (g.trace ((waves d).u A h n I δ - g.m)) (h*t) =
      h*deriv (background g A h) (h*t) - deriv (scan (observed d false h I δ) h) t := by
  have hw := observed_smooth z false hC
  have hb : ContDiff ℝ ∞ (background g A h) := trace_deriv d hv
  rw [trace_eq d z.path.pos,deriv_const_smul_field,
    deriv_sub (hb.differentiable (by simp) _) (hw.differentiable (by simp) _),
    smul_eq_mul,mul_sub,scan_one]

lemma lower (hd : Approx d h I δ t false e) (he : phase d h 1 I δ t = π/2)
    (hm : μ ≤ -WaveShape.slope d (h*t) I (π/2)) (hμ : 0 < μ)
    (hi : a ≤ I) (hB : 0 < B)
    (hk : B ≤ CylPath.rate d h 1 I (h*t)) :
    B*√(2*a)*μ - e ≤ -deriv (scan (observed d false h I δ) h) t := by
  have hu := hd.1
  rw [he] at hu
  have hr := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi zero_le_two)
  have hx := mul_le_mul (mul_le_mul hk hr (sqrt_nonneg _) (hB.trans_le hk).le)
    hm hμ.le (mul_nonneg (hB.trans_le hk).le (sqrt_nonneg _))
  linarith only [hx,(abs_le.mp hu).2]

theorem signal (d : Built g c A I₀) (hP : 0 < P) (ha : 0 < a) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I → a ≤ I →
      ∀ δ, (waves d).Critical g A h n I δ →
        ∃ y, b ≤ |deriv (g.trace ((waves d).u A h n I δ - g.m)) y| := by
  obtain ⟨B,_,hB,_,hk⟩ := d.margins
  obtain ⟨μ,hμ,hm⟩ := middle d
  obtain ⟨L,hL,hl⟩ := ready d hP
  obtain ⟨C,hC,hc⟩ := comparison d hP
  obtain ⟨K,hK,hb⟩ := bound d
  let b := B*√(2*a)*μ/2
  have h₀ : 0 < b := by unfold b; positivity
  refine ⟨b,h₀,?_⟩
  filter_upwards [hk,hl,hc,hb,upper_reg d,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos h₀ (add_pos hC hK)))]
    with h hv hz ht hu hw hh n I hr hi δ hd
  have z := hz n I hr δ hd
  obtain ⟨t,he⟩ := WaveDistinct.hit z.path δ (π/2)
  have hs := hm (h*t) I (π/2) z.path.act ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have h₁ := lower (ht n I hr δ hd t false) he hs hμ hi hB
    (hv (1,h*t,I) ⟨z.path.slope,z.path.act⟩).1.1
  rw [WaveSignal.weight,ite_eq_right (by decide),mul_one] at h₁
  refine ⟨h*t,le_trans ?_ (le_abs_self _)⟩
  rw [trace_velocity z hL hw]
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hu (h*t))).1 z.path.pos.le
  unfold b at *
  linarith only [h₁,h₂,(lt_div_iff₀' (add_pos hC hK)).mp hh]

end Tangential.WaveBand
