module
public import Proofs.GrowthRate.Angle

/-! The accumulated slope differs from its mean times distance by a bounded periodic term. -/
@[expose] public noncomputable section
namespace Tangential.GrowthRate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux GrowingAxis GrowthWeight GrowthGap LiftGap

variable {θ v : Line} {l ν : ℝ}

lemma periodic_bound (h : Continuous v) (hp : Function.Periodic v 1) :
    ∃ C > 0, ∀ x, |v x| ≤ C := by
  obtain ⟨B,hb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image h.abs.continuousOn
  refine ⟨|B|+1,by positivity,fun x => ?_⟩
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico one_pos x 0
  rw [zero_add] at hy
  rw [he]
  exact (hb ⟨y,Ico_subset_Icc_self hy,rfl⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))

lemma length_smooth (h : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Arc.length v) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun z =>
    (Arc.length_der h.continuous z).differentiableAt,?_⟩
  rwa [show deriv (Arc.length v) = v from funext fun z => (Arc.length_der h.continuous z).deriv]

lemma deviation (h : Continuous v) (hp : Function.Periodic v 1) :
    ∃ C > 0, ∀ t, |Arc.length v t - Arc.length v 1*t| ≤ C := by
  refine periodic_bound ((intervalIntegral.continuous_primitive
    (fun x y => h.intervalIntegrable (μ:=volume) x y) 0).sub (continuous_const.mul continuous_id')) ?_
  intro t
  change Arc.length v (t+1) - Arc.length v 1*(t+1) =
    Arc.length v t - Arc.length v 1*t
  rw [Arc.length_shift h hp]
  ring

def stretch (θ : Line) (k a : ℝ) : Line := fun z => θ (k*z+a)

lemma stretch_smooth (h : ContDiff ℝ ∞ θ) (k a : ℝ) : ContDiff ℝ ∞ (stretch θ k a) :=
  h.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

lemma stretch_der (h : ContDiff ℝ ∞ θ) (k a z : ℝ) :
    deriv (stretch θ k a) z = deriv θ (k*z+a)*k := by
  have he := (((h.differentiable (by simp)) (k*z+a)).hasDerivAt.comp z
    (((hasDerivAt_id' z).const_mul k).add_const a)).deriv
  rw [mul_one] at he
  exact he

theorem Profile.weight (h : Profile ν l θ) (hn : 0 < ν) {k : ℝ} (hk : 0 < k)
    (a : ℝ) : ∃ p, Slope ν (speed l (stretch θ k a)) p := by
  let v := speed l θ
  let m := Arc.length v 1
  have hc : ContDiff ℝ ∞ v := contDiff_const.mul h.smooth.sin
  have hm : 0 < m := hn.trans h.avg
  have hp : Function.Periodic v 1 := fun t => by rw [show v = speed l θ from rfl,
    speed,speed,h.periodic t]
  obtain ⟨C,hC,hb⟩ := deviation hc.continuous hp
  let A : Line := fun z => Arc.length v (k*z+a)/k
  have hs : ContDiff ℝ ∞ A := (stretch_smooth (length_smooth hc) k a).div_const k
  refine ⟨_,distance (r:=speed l (stretch θ k a)) hs (fun z => ?_)
    ⟨|l|,fun z => ?_⟩ hm h.avg (C:=(C+|m*a|)/k) (fun z => ?_)⟩
  · have he : deriv A z = v (k*z+a) := by
      have ht := ((Arc.length_der hc.continuous (k*z+a)).comp z
        (((hasDerivAt_id' z).const_mul k).add_const a)).div_const k
      have hh := ht.deriv
      rw [mul_one,mul_div_cancel_right₀ _ hk.ne'] at hh
      exact hh
    rw [he,abs_of_nonneg (h.pos _)]
    exact le_rfl
  · rw [speed,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have he := abs_sub_le (Arc.length v (k*z+a)) (m*(k*z+a)) (m*(k*z))
  rw [show m*(k*z+a)-m*(k*z) = m*a by ring] at he
  have ht := (abs_sub_abs_le_abs_sub (m*(k*z)) (Arc.length v (k*z+a)))
  rw [abs_sub_comm] at ht
  rw [abs_mul,abs_mul k z,abs_of_pos hk,abs_of_pos hm] at ht
  unfold A
  rw [abs_div,abs_of_pos hk,le_div_iff₀ hk,sub_mul,div_mul_cancel₀ _ hk.ne']
  unfold m at *
  linarith only [he,ht,hb (k*z+a)]

end Tangential.GrowthRate

