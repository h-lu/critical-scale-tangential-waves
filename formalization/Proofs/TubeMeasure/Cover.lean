module
public import Proofs.TubeMeasure.Region

/-! Uniqueness modulo the arclength period, with one representative on a half-open interval. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

variable {g : Geometry} {h : ℝ} {p q : Pt}

lemma angle_unique {T a b : ℝ} (ht : 0 < T) (ha : a ∈ Ico 0 T) (hb : b ∈ Ico 0 T)
    (he : SameAngle T a b) : a = b := by
  obtain ⟨m,hm⟩ := he
  have h := existsUnique_sub_zsmul_mem_Ico ht a 0
  have h₁ : a - (0:ℤ) • T ∈ Ico 0 (0+T) := by simpa using ha
  have h₂ : a - m • T ∈ Ico 0 (0+T) := by
    rw [zsmul_eq_mul,← hm,sub_sub_cancel,zero_add]
    exact hb
  have hh := h.unique h₁ h₂
  rw [← hh,Int.cast_zero,zero_mul] at hm
  exact sub_eq_zero.mp hm

lemma orbit (hg : g.Admissible) {s y t : ℝ} (he : SameAngle g.ell t y) :
    chart g h (t,s) = chart g h (y,s) := by
  obtain ⟨m,hm⟩ := he
  rw [show t = y+m*g.ell by linarith]
  exact (hg.frame.tube_period _).int_mul m y

namespace Tube
variable (b : Tube g h)
include b

lemma unique (hp : p ∈ cover g h) (hq : q ∈ cover g h)
    (he : chart g h p = chart g h q) : SameAngle g.ell p.1 q.1 ∧ p.2 = q.2 := by
  have ha := (distance b.geo hp).symm.trans
    ((congrArg g.distCurve he).trans (distance b.geo hq))
  have ht : SameAngle g.ell p.1 q.1 := by
    apply (facts b.geo (y:=p.1) (r:=h*p.2) (le_of_lt hp)).2.2.2.2
    change mag (chart g h p - g.γ q.1) = _
    rw [he,chart,tube_dist b.geo.frame,ha]
  have hf : g.tube q.1 (h*p.2) = g.tube q.1 (h*q.2) :=
    (orbit (h:=h) (s:=p.2) b.geo ht).symm.trans he
  rw [Geometry.tube,Geometry.tube,add_right_inj] at hf
  have hn : g.normal q.1 ≠ 0 := by
    intro hn
    have hw := b.geo.frame.n_unit q.1
    simp [hn,mag,dot2] at hw
  exact ⟨ht,mul_left_cancel₀ b.pos.ne' ((smul_left_injective ℝ hn) hf)⟩

lemma inj : InjOn (chart g h) (panel g h) := by
  intro p hp q hq he
  obtain ⟨ha,hb⟩ := b.unique (panel_subset hp) (panel_subset hq) he
  exact Prod.ext (angle_unique b.geo.length hp.1 hq.1 ha) hb

lemma image : chart g h '' panel g h = zone g := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hp => maps b.geo (panel_subset hp))) ?_
  intro x hx
  obtain ⟨y,r,he,hr⟩ := b.geo.frame.represent x
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico b.geo.length y 0
  rw [zsmul_eq_mul,zero_add] at hm
  have hu := mul_div_cancel₀ r b.pos.ne'
  refine ⟨(y-m*g.ell,r/h),⟨hm,?_⟩,?_⟩
  · change |h*(r/h)| < g.r₀
    rw [hu,hr]
    exact hx
  rw [← orbit (t:=y) b.geo ⟨m,by ring⟩,chart,hu]
  exact he.symm

end Tube

end Tangential.TubeMeasure
