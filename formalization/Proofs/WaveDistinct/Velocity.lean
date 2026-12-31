module
public import Proofs.WaveDistinct.Intervals

/-! The angular velocity of the corrected trace, with uniform control for arbitrarily small admissible actions. -/
@[expose] public noncomputable section
namespace Tangential.WaveDistinct
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

def sample (d : Built g c A I₀) (h I t : ℝ) := fun δ => corrected d h I δ (g.γ (h*t))

lemma value (z : Circuit d h 1 I n) (δ t : ℝ) :
    sample d h I t δ = PhaseReference.cut d h (face (h*t) I (phase d h 1 I δ t)) +
      WaveParam.correction d h I δ (g.γ (h*t)) := by
  have hv := base_eq z δ (x:=(t,0)) (by simpa using d.geo.tubular.1)
  rw [position,mul_zero,Arc.tube_zero] at hv
  rw [sample,corrected,Pi.add_apply,← hv]
  rfl

lemma cut_reg (z : Path d h 1 I) (y α : ℝ) :
    ContDiffAt ℝ ∞ (PhaseReference.cut d h) (face y I α) :=
  (d.inner.1.contDiffAt.comp _ (by fun_prop :
    ContDiffAt ℝ ∞ (fun p : WPoint => √h*p.2.2.1) _)).mul
      (d.profile.smooth 0 z.pos (inside z.act y α))

lemma derivative (z : Data d h I n) (δ t : ℝ) :
    HasDerivAt (sample d h I t)
      (√(2*I) * WaveShape.first (PhaseReference.cut d h) (h*t) I (phase d h 1 I δ t) +
        phaseDeriv (WaveParam.correction d h I) δ (g.γ (h*t))) δ := by
  have he := first_deriv ((cut_reg z.toPath (h*t) (phase d h 1 I δ t)).differentiableAt (by simp))
  have hs := he.comp δ ((hasDerivAt_id' δ).const_add (d.approx.tPath h 1 I (h*t)))
  rw [mul_one] at hs
  rw [show sample d h I t = _ from funext fun a => value z.toCircuit a t]
  exact hs.add (point_has z.solved _ _)

lemma near (d : Built g c A I₀) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I, Path d h 1 I → ∀ y α,
      |WaveShape.first (PhaseReference.cut d h) y I α - WaveShape.slope d y I α| ≤ C*h := by
  obtain ⟨C,hC,hb⟩ := (PhaseReference.difference d).estimate 1 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hv I z y α
  have hp := inside z.act y α
  have he := hv _ hp
  rw [zero_mul,exp_zero,one_mul,norm_iteratedFDeriv_one,Pi.sub_apply,
    fderiv_sub ((cut_reg z y α).differentiableAt (by simp))
      ((d.profile.reg 0 _ hp).differentiableAt (by simp)),pow_one] at he
  let h₁ := fderiv ℝ (PhaseReference.cut d h) (face y I α) - fderiv ℝ (d.coeff.W 0) (face y I α)
  rw [← Real.norm_eq_abs]
  exact (h₁.le_opNorm (CylColumns.dir CylColumns.et α)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (CylSize.dir_le (Or.inr rfl) α)).trans he)

lemma velocity (d : Built g c A I₀) (hP : 0 < P) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ t,
      Differentiable ℝ (sample d h I t) ∧ ∀ δ,
        |deriv (sample d h I t) δ - √(2*I)*WaveShape.slope d (h*t) I (phase d h 1 I δ t)| ≤ ε*√(2*I) := by
  obtain ⟨C,hC,hc⟩ := near d
  obtain ⟨B,hB,hb⟩ := correction_jets d hP 1 (P+1) (by positivity)
  filter_upwards [hc,Wall.small_iff.mp hb,Wall.Jet.small_one,WaveEquation.data d hP,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos he (add_pos hC hB)))]
    with h ht hu hh hz hw I n z hi t
  have v := hz I n z hi
  refine ⟨fun δ => (derivative v δ t).differentiableAt,fun δ => ?_⟩
  have h₁ := ht I z.toPath (h*t) (phase d h 1 I δ t)
  have h₂ := hu I n z hi δ (g.γ (h*t))
  rw [WaveResidual.jet_one,Real.rpow_add hh.1,Real.rpow_one] at h₂
  rw [(derivative v δ t).deriv,add_sub_right_comm,← mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have hv := (lt_div_iff₀ (add_pos hC hB)).mp hw
  linarith only [mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (2*I)),h₂,
    mul_le_mul_of_nonneg_left (WaveResidual.radius hh hP hi) (mul_pos hB hh.1).le,
    mul_le_mul_of_nonneg_right hv.le (sqrt_nonneg (2*I))]

end Tangential.WaveDistinct
