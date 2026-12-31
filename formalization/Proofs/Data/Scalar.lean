module
public import Proofs.Data.Cone

/-! Scalar comparison using only the two endpoints of the parameter
interval. No measurable choice of parameters along a solution is needed. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Set Filter
open scoped Topology

variable {f g : Line} {a b x y : ℝ}

lemma right_increase (h : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, 0 < f t → 0 < g t)
    (hx : 0 < f x) (hy : x < y) : ∃ t ∈ Icc x y, f x < f t := by
  have hn := (h x).continuousAt.eventually (lt_mem_nhds hx)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨t,h1,h2⟩ := exists_between (lt_min hy (show x < x+δ by linarith))
  obtain ⟨z,hz,he⟩ := mv_step (fun r _ => h r) h1
  have ha : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
    linarith [hz.2,lt_min_iff.mp h2]
  exact ⟨t,⟨h1.le,(lt_min_iff.mp h2).1.le⟩,
    sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr h1) (hp z (hb ha)))⟩

lemma no_decrease (h : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, 0 < f t → 0 < g t)
    (hx : 0 < f x) (hy : x ≤ y) : f x ≤ f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy) hc.continuousOn
  have h1 : f x ≤ f t := hm ⟨le_rfl,hy⟩
  rcases ht.2.eq_or_lt with rfl|ht'
  · exact h1
  obtain ⟨s,hs,he⟩ := right_increase h hp (hx.trans_le h1) ht'
  exact False.elim (he.not_ge (hm ⟨ht.1.trans hs.1,hs.2⟩))

structure Scalar (f g : Line) : Prop where
  deriv : ∀ z, HasDerivAt f (g z) z
  rate : ∃ C ρ : ℝ, ρ < 1/20 ∧ ∀ z, f z ≤ C*Real.exp (ρ*|z|)
  bound : ∀ z, ∃ γ ∈ Icc (1/20:ℝ) (3/2), 2*γ*f z ≤ g z

def rescale (f : Line) (a : ℝ) : Line := fun z => Real.exp (-a*z)*f z
lemma rescale_deriv (h : ∀ t, HasDerivAt f (g t) t) (a z : ℝ) :
    HasDerivAt (rescale f a) (Real.exp (-a*z)*(g z-a*f z)) z := by
  convert (((hasDerivAt_id' z).const_mul (-a)).exp).mul (h z) using 1
  · rfl
  · ring

namespace Scalar
variable (h : Scalar f g)
include h
lemma nonpos (x : ℝ) : f x ≤ 0 := by
  by_contra! hx
  let a : ℝ := 1/20
  have he (t : ℝ) (ht : 0 < rescale f a t) : 0 < Real.exp (-a*t)*(g t-a*f t) := by
    obtain ⟨γ,hγ,hg⟩ := h.bound t
    have h1 : 0 < f t := pos_of_mul_pos_right ht (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right hγ.1 h1.le
    unfold a; exact mul_pos (Real.exp_pos _) (by linarith only [h1,h2,hg])
  have hp : 0 < rescale f a x := mul_pos (Real.exp_pos _) hx
  obtain ⟨C,ρ,hr,hb⟩ := h.rate
  have hl : Tendsto (fun z => (ρ-a)*z) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (sub_neg.mpr hr)).mpr tendsto_id
  have hk : Tendsto (fun z => C*Real.exp ((ρ-a)*z)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp hl).const_mul C
  obtain ⟨t,ht,ht',ht''⟩ := ((hk.eventually (gt_mem_nhds hp)).and
    ((eventually_ge_atTop 0).and (eventually_ge_atTop x))).exists
  refine ht.not_ge ((no_decrease (rescale_deriv h.deriv a) he hp ht'').trans ?_)
  have hu := mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos (-a*t)).le
  rw [abs_of_nonneg ht',mul_left_comm,← Real.exp_add,show -a*t+ρ*t = (ρ-a)*t by ring] at hu
  exact hu

lemma zero_forward (hx : f x = 0) (hy : x ≤ y) : f y = 0 ∧ g y = 0 := by
  have hd := rescale_deriv h.deriv 3
  have hm : Monotone (rescale f 3) := by
    apply monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    intro z
    obtain ⟨γ,hγ,hg⟩ := h.bound z
    rw [(hd z).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by
      linarith only [hg,mul_le_mul_of_nonpos_right hγ.2 (h.nonpos z)])
  have hh := hm hy
  rw [rescale,rescale,hx,mul_zero] at hh
  have he := (h.nonpos y).antisymm (nonneg_of_mul_nonneg_right hh (Real.exp_pos _))
  have hmax : IsLocalMax f y := Eventually.of_forall fun x => (h.nonpos x).trans_eq he.symm
  exact ⟨he,((h.deriv y).deriv.symm.trans hmax.deriv_eq_zero)⟩

end Scalar
end Tangential.Data
