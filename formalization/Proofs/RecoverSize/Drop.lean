module
public import Proofs.RecoverFit.Recover

/-! A definite drop along an interval whose length is independent of the action. -/
@[expose] public noncomputable section
namespace Tangential.RecoverSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam WaveSpatial WaveSignal RecoverOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

lemma window (z : Circuit d h 1 I n) (hK : 0 < K)
    (hk : ∀ t, |CylPath.rate d h 1 I (h*t)| ≤ K) (δ : ℝ) :
    ∃ a, ∀ t ∈ Ioo a (a+π/4/K), phase d h 1 I δ t ∈ Icc (π/4) (3*π/4) := by
  obtain ⟨a,ha⟩ := WaveDistinct.hit z δ (π/2)
  refine ⟨a,fun t ht => ?_⟩
  have he := line_dist_le (z.derivative δ) hk t a
  rw [ha,abs_of_pos (sub_pos.mpr ht.1)] at he
  have hb := mul_le_mul_of_nonneg_left (show t-a ≤ π/4/K from by linarith only [ht.2]) hK.le
  rw [mul_div_cancel₀ _ hK.ne'] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he.trans hb)
  constructor <;> linarith

lemma lower_deriv (hμ : 0 < μ) (ha : 0 < a)
    (hk : a ≤ CylPath.rate d h 1 I (h*t))
    (hs : μ ≤ -WaveShape.slope d (h*t) I (phase d h 1 I δ t))
    (he : Approx d h I δ t true (C*h*weight true I)) (hc : C*h ≤ a*μ/2) :
    deriv (scan (observed d true h I δ) h) t ≤ -(a*μ/2*√(2*I)) := by
  have hr := Real.sqrt_nonneg (2*I)
  have ht := (abs_le.mp he.1).2
  change _ ≤ C*h*√(2*I) at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hc hr,
    mul_le_mul_of_nonneg_right (mul_le_mul hk hs hμ.le (ha.trans_le hk).le) hr]

theorem decrease (d : Built g c A I₀) (hP : 0 < P) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∃ x y,
        b*√(2*I) ≤ observed d true h I δ x - observed d true h I δ y := by
  obtain ⟨a,K,ha,hK,hk⟩ := d.margins
  obtain ⟨μ,hμ,hm⟩ := WaveShape.middle d
  obtain ⟨L,hL,hl⟩ := ready d hP
  obtain ⟨C,hC,hc⟩ := comparison d hP
  refine ⟨a*μ/2*(π/4/K),by positivity,?_⟩
  filter_upwards [hk,hl,hc,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (show 0 < a*μ/2/C by positivity))] with h hv hz ht hh n I hr δ hd
  have z := hz n I hr δ hd
  have hs (t : ℝ) := (hv (1,h*t,I) ⟨z.path.slope,z.path.act⟩).1
  obtain ⟨s,he⟩ := window z.path hK (fun t => by
    rw [CylPath.rate,abs_of_pos (ha.trans_le (hs t).1)]
    exact (hs t).2) δ
  have hf : Differentiable ℝ (scan (observed d true h I δ) h) :=
    ((observed_smooth z true hL).differentiable (by simp)).comp (f:=fun t => h*t) (by fun_prop)
  have hu := WaveDistinct.upper hf (show s < s+π/4/K by
    exact lt_add_of_pos_right _ (by positivity)) (fun t hT =>
    lower_deriv hμ ha (hs t).1 (hm (h*t) _ _ z.path.act (he t hT)) (ht n I hr δ hd t true)
      ((le_div_iff₀' hC).mp hh))
  refine ⟨h*s,h*(s+π/4/K),?_⟩
  unfold scan at hu
  linarith only [hu]

end Tangential.RecoverSize
