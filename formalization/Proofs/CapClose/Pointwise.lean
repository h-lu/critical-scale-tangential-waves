module
public import Proofs.CapClose.Enter

/-! A uniform normal Lipschitz bound converts projected L² errors to pointwise errors. -/
@[expose] public noncomputable section
namespace Tangential.CapClose
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall CapField CapOrbit CapDrift CapSpace WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

lemma small_line (hC : 0 < C) (he : 0 < e) :
    ∃ ε > 0, ∀ u : Line, Track u (deriv u) → (∀ s, |deriv u s| ≤ C) →
      ‖pack u‖ < ε → ∀ s, |u s| ≤ e := by
  let r := e/2/C
  have hr : 0 < r := by unfold r; positivity
  refine ⟨√(r*(e/2)^2),by positivity,fun u hu hd hn s => ?_⟩
  by_contra! h
  have ht (y : ℝ) (hy : y ∈ Icc s (s+r)) : (e/2)^2 ≤ u y^2 := by
    have hh := (convex_Icc (𝕜:=ℝ) s (s+r)).norm_image_sub_le_of_norm_deriv_le
      (f:=u) (fun t _ => (hu.has t).differentiableAt)
      (C:=C) (fun t _ => by rw [Real.norm_eq_abs]; exact hd t)
      (left_mem_Icc.mpr (by linarith)) hy
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy.1)] at hh
    have hh' := hh.trans ((mul_le_mul_of_nonneg_left (show y-s ≤ r by linarith [hy.2])
      hC.le).trans_eq (mul_div_cancel₀ _ hC.ne'))
    rw [← sq_abs (u y)]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hh',h,abs_sub_abs_le_abs_sub (u s) (u y),abs_sub_comm (u s) (u y)]
  have hi := setIntegral_mono_on (integrableOn_const (by simp :
    volume (Icc s (s+r)) ≠ ⊤)) hu.base.integrable_sq.integrableOn measurableSet_Icc ht
  have hx := hi.trans (setIntegral_le_integral hu.base.integrable_sq
    (Eventually.of_forall fun y => sq_nonneg _))
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,add_sub_cancel_left,
    ENNReal.toReal_ofReal hr.le,← square_norm hu.base] at hx
  exact hn.not_ge (sqrt_le_iff.mpr ⟨norm_nonneg _,hx⟩)

lemma normal_bound (d : Built g c A I₀) (hb : 0 < B) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ∀ t Z, action Z ≤ I₀ →
      ∀ s, |deriv (gap d h f t Z).1 s| ≤ C := by
  obtain ⟨C,hC,hc⟩ := normal_jets d hb 1
  obtain ⟨D,hD,hd⟩ := (PhaseWindow.ds_rapid (PhaseWindow.actualW d)).base 0
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc,hd,d.valid,upper_sol d] with h he ht hh ha f hf t Z hz s
  have hu := (slice_y ((reg hh (hf.smooth d.geo ha)).differentiable (by simp)) (t,s))
  have hv := (PhaseInterior.profile d hh).normal _ (PhaseInterior.zone_patch d
    (CapEmbed.in_zone (h*t) hz)) s
  have hx := he f hf (t,s)
  rw [next_y,mixed_zero] at hx
  have hy := ht (1,h*t,s,Z) (CapEmbed.in_zone (h*t) hz)
  simp only [PhaseBound.weight,zero_mul,exp_zero,pow_zero,mul_one] at hy
  exact ((congrArg abs (hu.sub hv).deriv).trans_le ((abs_sub ..).trans (add_le_add hx hy)))

lemma pointwise (d : Built g c A I₀) (hb : 0 < B) (he : 0 < e) :
    ∃ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Bounded g A B h f → ∀ t Z, action Z ≤ I₀ →
      ‖CapProject.read d h f t - sheet d h (base h t Z)‖ < ε →
        ∀ s, |(gap d h f t Z).1 s| ≤ e := by
  obtain ⟨C,hC,hc⟩ := normal_bound d hb
  obtain ⟨ε,hε,hx⟩ := small_line hC he
  refine ⟨ε,hε,?_⟩
  filter_upwards [hc,d.valid,upper_sol d] with h he hh ha f hf t Z hz ht
  have hs := hf.smooth d.geo ha
  rw [← gap_space hh hs hz] at ht
  exact hx _ (gap_side hh hs hz t).normal (he f hf t Z hz) ((norm_fst_le _).trans_lt ht)

end Tangential.CapClose
