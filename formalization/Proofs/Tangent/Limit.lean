module
public import Proofs.Tangent.Green

/-! Decay of the projected forcing and the leading normal coefficient
of the physical length derivative. -/
public noncomputable section
namespace Tangential.Tangent
open Tail Filter Set MeasureTheory Real
open scoped Topology
variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
variable {c : Cells} {G V : α → Field} {T : α → ℝ}

omit [l.IsCountablyGenerated] in
lemma length_exp_zero {r : ℝ} (hr : 0 < r) (ht : Tendsto T l atTop) (A : ℝ) :
    Tendsto (fun i => A*exp (-r*(T i/2))*(T i/2)) l (𝓝 0) := by
  have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((ht.atTop_div_const (by norm_num : (0:ℝ) < 2)).const_mul_atTop hr)
  have hk := hh.const_mul (A/r)
  rw [mul_zero] at hk
  refine hk.congr fun i => ?_
  simp only [Function.comp_apply,pow_one,neg_mul]
  field_simp

variable (hc : c.Lines) (hq : c.PulseStatement)
    (hv : ∀ᶠ i in l, Motion c (T i) (G i) (V i)) (ht : Tendsto T l atTop)
include hc hq hv ht

lemma bound : ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l,
    Uniform (window (T i)) (field (G i) (V i) (T i)) (M/amp c (T i)) := by
  obtain ⟨b,hb,he⟩ := control hc hq
  obtain ⟨_,_,B,_,_,_,hB,_,hh⟩ := trace_bounds hc hq (hv.mono fun _ hi => hi.wave) ht
  refine ⟨B/b,by positivity,?_⟩
  filter_upwards [ht.eventually he,hv,hh] with i hk hi hd
  have ha := amp_pos c (T i)
  rw [div_right_comm]
  refine hk _ _ hi _ (div_pos hB ha) (fun s => (le_div_iff₀ ha).mpr ?_)
  rw [mul_comm,← abs_of_pos ha,← abs_mul]
  exact (hd.2.2.1 s).trans (unweight hB _)

lemma end_projection :
    Tendsto (fun i => amp c (T i)*proj c.φplus (V i) (T i/2)) l (𝓝 (-c.μ*c.CQ)) := by
  have hw := hv.mono fun _ hi => hi.wave
  obtain ⟨M,hM,hm⟩ := bound hc hq hv ht
  obtain ⟨C,b,hC,hb,he⟩ := hc.end_estimate hq
  have h₁ : Tendsto (fun i => proj c.φplus (V i) 0) l (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x:=M)).div_atTop (amp_top hc ht)).mul_const
      (∫ s, |c.φplus s|)
    rw [zero_mul] at hh
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_ hh
    filter_upwards [hm,hv] with i hk hi
    apply abs_proj (mode_int hc hc.upper_mode.1)
    intro s
    have hx := hk (s,0) (by change |(0:ℝ)| ≤ T i/2; rw [abs_zero]; exact (half_pos hi.wave.2.1).le)
    simpa only [field,physicalVariation,zMul,Pi.add_apply,Pi.mul_apply,zero_mul,
      Pi.smul_apply,smul_zero,add_zero] using hx
  have h₂ : Tendsto (fun i => ∫ z in (0:ℝ)..T i/2,
      exp (c.μ*z)*(2*proj c.φplus (G i*field (G i) (V i) (T i)) z)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (length_exp_zero (lt_min hc.mu_pos hb) ht (2*C*M*(∫ s, |c.φplus s|)))
    filter_upwards [ht.eventually he,hm,hv] with i hh hk hi
    exact hi.source_estimate hc hC hM (hh _ (.inl hi.wave)) hk
  have h₃ := accel_mode hc hq hw ht hc.upper_mode.1 (first_mode hc hq hw ht)
  simp_rw [trace_proj] at h₃
  have hl := ((((h₁.const_mul c.μ).add h₂).sub (h₃.div_const 2)).div_const c.μ)
  have hp := hc.mu_pos
  rw [show (c.μ*0+0-c.μ^2*(2*c.CQ)/2)/c.μ = -c.μ*c.CQ by field_simp; ring] at hl
  apply hl.congr'
  filter_upwards [hv] with i hi
  rw [← hi.green hc,add_sub_cancel_right,mul_div_cancel_left₀ _ hp.ne']

end Tangential.Tangent
