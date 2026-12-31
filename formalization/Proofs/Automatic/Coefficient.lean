module
public import Proofs.Automatic.Projection

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}
namespace OuterScale
variable (s : OuterScale g A a C)

def error (n : ℕ) := s.shift n • (lap s.d.p ∘ s.point n)
def coef (n : ℕ) := weight * (s.Q n * s.Q n + s.error n)

lemma Q_val : Tracks s.Q level := by
  intro τ ht z Z hz
  choose r hr he using fun n => Blowup.increment s.d.q_reg (s.X (τ n))
    (s.frame (Z n)) (s.dp (τ n))
  have ha : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (s.small.comp ht)
      (fun n => (hr n).1.le) (fun n => (hr n).2.le)
  have hf := s.frame_reg.continuous.continuousAt.tendsto.comp hz
  have hx : Tendsto (fun n => Blowup.move (s.X (τ n)) (r n) (s.frame (Z n)))
      atTop (𝓝 (g.γ s.y)) := by simpa using! (s.center.comp ht).add (ha.smul hf)
  have hc : Continuous (fun p : Pt × Pt => fderiv ℝ s.d.q p.1 p.2) :=
    ((s.d.q_reg.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hv := ((hc.continuousAt.tendsto.comp (hx.prodMk_nhds hf)).const_mul s.σ).const_add 1
  simp only [Function.comp_apply,s.projection] at hv
  refine hv.congr' ?_
  filter_upwards [ht.eventually (s.center.eventually (s.d.opened.mem_nhds (s.d.at_curve s.y)))]
    with n hn
  rw [he,s.d.q_eq hn,Q,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  have hh := s.dp (τ n)
  unfold point
  field_simp
  linarith only [show s.σ*g.q (s.X (τ n)) = s.D (τ n) from s.sign _]

lemma Q_slope : Slope s.Q level :=
  ⟨fun n => (s.d.q_reg.comp (s.point_reg n)).const_smul (s.σ/s.D n),level_reg,s.Q_val,s.Q_der⟩

lemma error_slope : Slope s.error 0 := by
  refine ⟨fun n => (s.d.p_reg.comp (s.point_reg n)).const_smul (s.shift n),contDiff_const,?_,?_⟩
  · intro τ ht z Z hz
    simpa using! (s.shift_limit.comp ht).mul (s.d.p_reg.continuous.continuousAt.tendsto.comp
      (s.points ht hz))
  intro τ ht z Z hz
  have h : dx (0:Field) z = 0 := (hasDerivAt_const z.1 (0:ℝ)).deriv
  simp only [error,dx_smul,Pi.smul_apply,smul_eq_mul,s.point_x s.d.p_reg,h]
  simpa using! (s.shift_limit.comp ht).mul ((s.small.comp ht).mul
    (s.slope_limit s.d.p_reg ht hz))

lemma coef_slope : Slope s.coef source := by
  simpa only [add_zero] using! (Slope.const weight_reg).mul
    ((s.Q_slope.mul s.Q_slope).add s.error_slope)

lemma increasing : ∀ᶠ n in atTop, ∀ z ∈ box, 1/4 ≤ dx (s.coef n) z := by
  apply box_eventually
  intro τ ht z hZ Z hz
  exact (s.coef_slope.der ht hz).eventually (le_mem_nhds (source_slope hZ))

end OuterScale

end Tangential.Wall.Automatic
