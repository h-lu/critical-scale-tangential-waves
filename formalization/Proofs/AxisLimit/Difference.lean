module
public import Proofs.AxisLimit.Simple

/-! Pass pointwise limits through the tangential derivative under the local second derivative bound. -/
@[expose] public noncomputable section
namespace Tangential.AxisLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux Rates

variable {F : ℕ → Field} {ν : ℝ} {φ p : Line}

lemma tilt_local (h : Tilted ν F) (z : ℝ) :
    ∃ C > 0, ∀ n s y, |y-z| ≤ 1 → |F n (s,y)| ≤ C*exp (-1*|s|) := by
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  refine ⟨C*exp (|ν| *(|z|+1)),by positivity,fun n s y hy => ?_⟩
  rw [mul_assoc,← exp_add,add_comm]
  refine (hb n (s,y)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (add_le_add le_rfl ?_)) hC.le)
  exact mul_le_mul (le_abs_self _) (by linarith [abs_sub_abs_le_abs_sub y z]) (abs_nonneg _)
    (abs_nonneg _)

lemma tilt_lip (h : Higher (Tilted ν) 1 F) (z : ℝ) :
    ∃ C > 0, ∀ n s t, |t-z| ≤ 1 → |F n (s,z)-F n (s,t)| ≤ C*|t-z| := by
  obtain ⟨C,hC,hb⟩ := tilt_local h.2.2.2 z
  refine ⟨C,hC,fun n s t ht => ?_⟩
  rw [abs_sub_comm t]
  exact line_dist_unit (f:=fun q => F n (s,q)) (g:=fun q => dy (F n) (s,q))
    (fun q => slice_y (h.diff n) (s,q)) (fun y hy => (hb n s y hy).trans
      (Tail.unweight hC s)) ((abs_sub_comm z t).trans_le ht)

lemma near (h : Higher (Tilted ν) 1 F)
    (ht : ∀ s, Tendsto (fun n => F n (s,0)) atTop (𝓝 (φ s))) : Near F φ := by
  obtain ⟨C,hC,hb⟩ := tilt_local h.1.2 0
  obtain ⟨D,_,hd⟩ := tilt_lip h 0
  refine ⟨h.base.1,fun s z hz => ?_,C,hC,by simpa using hb⟩
  refine (ht s).congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun n => D*|z n-0|) atTop (𝓝 0) by simpa using hz.abs.const_mul D))
  · filter_upwards [hz.abs.eventually (ge_mem_nhds (show |(0:ℝ)| < 1 by simp))] with n hn
    rw [Real.dist_eq]
    exact hd n s (z n) (by simpa using hn)

lemma derive (h : Higher (Tilted ν) 2 F) (hp : Differentiable ℝ p)
    (ht : ∀ s z, Tendsto (fun n => F n (s,z)) atTop (𝓝 (p z*φ s))) (s z : ℝ) :
    Tendsto (fun n => dy (F n) (s,z)) atTop (𝓝 (deriv p z*φ s)) := by
  obtain ⟨D,hD,hd⟩ := tilt_lip h.2.2 z
  let g (t) := p t*φ s
  have hg : HasDerivAt g (deriv p z*φ s) z := (hp z).hasDerivAt.mul_const _
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := show 0 < ε/3 by positivity
  have hb : Tendsto (fun t => D*|t-z|) (𝓝[>] z) (𝓝 0) := by
    simpa using ((((tendsto_id (α:=ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi z) (a:=z))).sub_const z).abs.const_mul D)
  have hx1 : ∀ᶠ t in 𝓝[>] z, z < t := self_mem_nhdsWithin
  have hx2 : ∀ᶠ t in 𝓝[>] z, t < z+1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one z))
  obtain ⟨t,htz,ht1,ht2,ht3⟩ := (hx1.and (hx2.and
    ((hb.eventually (gt_mem_nhds he)).and (hs.eventually (Metric.ball_mem_nhds _ he))))).exists
  have hv : z < t := htz
  have hq : Tendsto (fun n => (F n (s,t)-F n (s,z))/(t-z)) atTop (𝓝 (slope g z t)) := by
    rw [slope_def_field]
    exact ((ht s t).sub (ht s z)).div_const _
  filter_upwards [hq.eventually (Metric.ball_mem_nhds _ he)] with n hn
  obtain ⟨x,hx,hx'⟩ := mv_step (u:=fun y => F n (s,y)) (v:=fun y => dy (F n) (s,y))
    (fun q _ => slice_y (h.diff n) (s,q)) hv
  rw [hx',mul_div_cancel_left₀ _ (sub_ne_zero.mpr hv.ne')] at hn
  have hu : dist (dy (F n) (s,z)) (dy (F n) (s,x)) < ε/3 := by
    rw [Real.dist_eq]
    have hk : |x-z| ≤ |t-z| := by
      rw [abs_of_pos (sub_pos.mpr hx.1),abs_of_pos (sub_pos.mpr hv)]
      linarith [hx.2]
    have hl : |t-z| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hv)]; linarith
    exact (hd n s x (hk.trans hl)).trans_lt
      ((mul_le_mul_of_nonneg_left hk hD.le).trans_lt ht2)
  exact (dist_triangle4 _ (dy (F n) (s,x)) (slope g z t) _).trans_lt (by
    linarith only [ht3,hu,hn])

end Tangential.AxisLimit

