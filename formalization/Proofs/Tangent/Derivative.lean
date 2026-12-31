module
public import Proofs.Tangent.Limit

/-! The scaled derivative of stress, and the reciprocal limit for
the derivative of period in the original stress parameter. -/
public noncomputable section
namespace Tangential
open Tail Filter Set MeasureTheory Real
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line}
variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated]

namespace Tangent

lemma pairing {X Y : α → Line} {C B : ℝ} {f : Line} (hf : Integrable f)
    (hx : ∀ᶠ i in l, Continuous (X i) ∧ ∀ s, |X i s| ≤ C)
    (hy : ∀ᶠ i in l, Continuous (Y i) ∧ ∀ s, |Y i s| ≤ B*exp (-1*|s|))
    (he : ∀ s, Tendsto (fun i => Y i s) l (𝓝 (f s))) :
    Tendsto (fun i => (∫ s, X i s*Y i s) - ∫ s, X i s*f s) l (𝓝 0) := by
  have hm : Tendsto (fun i => ∫ s, X i s*(Y i s - f s)) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((((exp_abs_int one_pos).const_mul B).add hf.abs).const_mul C) ?_
    · filter_upwards [hx,hy] with i h k
      exact h.1.aestronglyMeasurable.mul (k.1.aestronglyMeasurable.sub hf.aestronglyMeasurable)
    · filter_upwards [hx,hy] with i h k
      filter_upwards with s
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (h.2 s) ((abs_sub ..).trans (add_le_add (k.2 s) le_rfl))
        (abs_nonneg _) ((abs_nonneg _).trans (h.2 s))
    filter_upwards with s
    have hh := ((he s).sub_const (f s)).abs.const_mul C
    rw [sub_self,abs_zero,mul_zero] at hh
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [hx] with i hi
    exact (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (hi.2 s) (abs_nonneg _))
  rw [integral_zero] at hm
  apply hm.congr'
  filter_upwards [hx,hy] with i h k
  have hi : Integrable (Y i) := ((exp_abs_int one_pos).const_mul B).mono'
    k.1.aestronglyMeasurable (Eventually.of_forall fun s => k.2 s)
  have hd : ∀ᵐ s ∂volume, ‖X i s‖ ≤ C := Eventually.of_forall fun s => h.2 s
  simp_rw [mul_sub,integral_sub (hi.bdd_mul h.1.aestronglyMeasurable hd)
    (hf.bdd_mul h.1.aestronglyMeasurable hd)]

lemma derivative_limit {G V : α → Field} {T : α → ℝ} (hc : c.Lines) (hq : c.PulseStatement)
    (hv : ∀ᶠ i in l, Motion c (T i) (G i) (V i)) (ht : Tendsto T l atTop) :
    Tendsto (fun i => amp c (T i)^2*(∫ s, V i (s,T i/2)*dy (dy (G i)) (s,T i/2))) l
      (𝓝 (-2*c.μ^3*c.CQ^2)) := by
  have hw := hv.mono fun _ hi => hi.wave
  obtain ⟨M,_,hm⟩ := bound hc hq hv ht
  obtain ⟨_,_,B,_,_,_,_,_,hb⟩ := trace_bounds hc hq hw ht
  let X (i) := Tail.trace c (T i) (V i)
  let Y (i) := Tail.trace c (T i) (dy (dy (G i)))
  let a := c.μ^2*(2*c.CQ)
  have hx : ∀ᶠ i in l, Continuous (X i) ∧ ∀ s, |X i s| ≤ M := by
    filter_upwards [hv,hm] with i hi h
    refine ⟨continuous_const.mul (hi.core.smooth.continuous.comp
      (continuous_id.prodMk continuous_const)),fun s => ?_⟩
    have ht' := half_pos hi.wave.2.1
    have he := h (s,T i/2) (abs_of_pos ht').le
    rw [hi.at_half,le_div_iff₀ (amp_pos ..),mul_comm] at he
    unfold X Tail.trace
    rw [abs_mul,abs_of_pos (amp_pos ..)]
    exact he
  have hp := pairing (X:=X) (Y:=Y) (B:=B) ((mode_int hc hc.upper_mode.1).const_mul a)
    hx (hb.mono fun _ h => ⟨h.2.1,h.2.2.1⟩) (accel_limit hc hq hw ht)
  have hd := hp.add ((end_projection hc hq hv ht).const_mul a)
  rw [show 0+a*(-c.μ*c.CQ) = -2*c.μ^3*c.CQ^2 by unfold a; ring] at hd
  apply hd.congr
  intro i
  have h₁ : (∫ s, X i s * (a*c.φplus s)) =
      a*(amp c (T i)*proj c.φplus (V i) (T i/2)) := by
    simp_rw [mul_left_comm (X i _) a,integral_const_mul]
    exact congrArg (a*·) (trace_proj ..)
  simp only [h₁,sub_add_cancel]
  unfold X Y Tail.trace
  simp_rw [mul_mul_mul_comm (amp c (T i)) _ (amp c (T i)),← sq,integral_const_mul]

end Tangent

open Tangent in
theorem PeriodData.slope_asymptotic (h : PeriodData c F P) :
    Tendsto (fun H => H * deriv c.L H) (𝓝[>] 0) (𝓝 (-1/c.μ)) := by
  choose! v hv using fun H (hi : H ∈ Ioo 0 c.HStar) => h.motion hi
  have hi : ∀ᶠ H in 𝓝[>] (0:ℝ), H ∈ Ioo 0 c.HStar := Ioo_mem_nhdsGT h.lines.hStar_pos
  have ht : Tendsto c.L (𝓝[>] 0) atTop := h.length_eq.symm ▸ h.toValleyPath.length_zero
  have hm := hi.mono fun H hh => (hv H hh).1
  have hd := derivative_limit h.lines h.planar.pulse hm ht
  have hs := stress_limit h.lines h.planar.pulse (hm.mono fun H hh => hh.wave) ht
  have hp := h.lines.mu_pos
  have hq := CQ_pos h.lines h.planar.pulse
  have hn : -2*c.μ^3*c.CQ^2 ≠ 0 := by positivity
  have he := hs.div hd hn
  rw [show 2*c.μ^2*c.CQ^2/(-2*c.μ^3*c.CQ^2) = -1/c.μ by field_simp] at he
  apply he.congr'
  filter_upwards [hi] with H hH
  have hh : c.stress (c.WH H) 0 = H := h.left hH
  rw [Pi.div_apply,hh,(hv H hH).2,mul_div_mul_left _ _ (pow_ne_zero 2 (amp_pos ..).ne'),
    div_inv_eq_mul]

end Tangential
