module
public import Proofs.NeumannGap.Wronskian

/-! The constraint multiplier and the direction of all changes of sign. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {U f k : Line} {A : LineForm.Weight} {d l a x y r : ℝ}

lemma Shift.cont (hs : Shift U A d) : Continuous U := by
  rw [show U = fun s => 1+A s^2-d from funext fun s => by linarith [hs.square s]]
  exact (continuous_const.add (A.continuous.pow _)).sub continuous_const

namespace Obstruction
variable (h : Obstruction U k f l a)
include h

lemma residual_eq (s : ℝ) : residual U f s = l * f s + a * k s := by
  rw [residual,h.ode]; ring

lemma homogeneous (hi : Index U) (hs : Shift U A d)
    (hr : 0 < r) (hz : f r = 0) (hd : deriv f r ≤ 0) (ha : a = 0) : False := by
  have he (s : ℝ) : deriv (deriv f) s = (U s-l)*f s := by rw [h.ode,ha,zero_mul,sub_zero]
  have hg : deriv f r < 0 := by
    refine lt_of_le_of_ne hd fun ht => h.ne ?_
    exact linear_Cauchy (hs.cont.sub continuous_const) (fun x => (h.reg.diff x).hasDerivAt)
      (fun x => (h.reg.d2 x).hasDerivAt.congr_deriv (he x)) hz ht
  exact hi.forbid_shift (g:=0) hs h.reg hr hz hg h.le
    (fun s => by rw [h.residual_eq,ha,zero_mul,Pi.zero_apply]) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

lemma force (hi : Index U) (hs : Shift U A d) (hk : Regular k) (hp : ∀ x, 0 < k x)
    (hm : AntitoneOn (fun s => -residual U k s / k s) (Ici 0))
    (hr : 0 < r) (hz : f r = 0) (hd : deriv f r ≤ 0) (ha : 0 < a) : False := by
  have hn : deriv (deriv f) r < 0 := by
    rw [h.ode,hz,mul_zero,zero_sub]
    exact neg_lt_zero.mpr (mul_pos ha (hp r))
  obtain ⟨b,hb,he,hw,hg⟩ := minimum h.reg hk hp hz hd hn
  let c := f b / k b
  let w := fun x => f x - c * k x
  let p := fun s => a + c*l + c * (-residual U k s / k s)
  have ht : 0 < b := hr.trans hb
  have hc : c < 0 := div_neg_of_neg_of_pos hg (hp b)
  have hq : MonotoneOn p (Ici 0) := by
    intro x hx y hy hxy
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (hm hx hy hxy) hc.le)
  have hz' : w b = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hp b).ne').symm
  have hs' : deriv w b < 0 := by
    rw [show deriv w b = deriv f b - c * deriv k b from subtract_slope h.reg hk c b]
    rw [wr,sub_neg] at hw
    unfold c
    rw [sub_neg,div_mul_eq_mul_div,lt_div_iff₀ (hp b)]
    exact hw
  have he' (s : ℝ) : residual U w s = l * w s + p s * k s := by
    unfold residual w p
    rw [subtract_second h.reg hk,h.ode]
    unfold residual
    have hh := (hp s).ne'
    field_simp
    ring
  have h0 : p b = 0 := by
    have h₂ : deriv (deriv w) b = 0 := by
      rw [h.reg.wr_eq hk] at he
      rw [show deriv (deriv w) b = _ from subtract_second h.reg hk c b]
      unfold c
      rw [div_mul_eq_mul_div,sub_eq_zero,eq_div_iff (hp b).ne']
      exact sub_eq_zero.mp he
    have hh := he' b
    rw [residual,h₂,hz',mul_zero,mul_zero,sub_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (hp b).ne'
  refine hi.forbid_shift (g:=fun s => p s * k s) hs (h.reg.subtract hk c) ht hz' hs' h.le he'
    (fun s h => ?_) (fun s h => ?_)
  · exact mul_nonpos_of_nonpos_of_nonneg ((hq h.1.le ht.le h.2.le).trans_eq h0) (hp s).le
  exact mul_nonneg (h0.symm.trans_le (hq ht.le (ht.trans (mem_Ioi.mp h)).le (mem_Ioi.mp h).le))
    (hp s).le

theorem direction (hi : Index U) (hs : Shift U A d) (hk : Regular k) (hp : ∀ s, 0 < k s)
    (hm : AntitoneOn (fun s => -residual U k s / k s) (Ici 0))
    (hx : 0 ≤ x) (hxy : x < y) (h₁ : 0 < f x) : 0 ≤ f y := by
  by_contra! h₂
  obtain ⟨r,hr,hz,hd⟩ := crossing h.reg hx hxy h₁ h₂
  rcases h.mult.eq_or_lt with ha|ha
  · exact h.homogeneous hi hs hr hz hd ha.symm
  exact h.force hi hs hk hp hm hr hz hd ha

end Obstruction

end Tangential.NeumannGap

