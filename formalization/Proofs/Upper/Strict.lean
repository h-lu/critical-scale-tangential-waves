module
public import Proofs.Upper.Wall

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u V : Field} {M : ℝ}

lemma Domain.collar_positive (d : Domain S) (hu : Classical S u) (hn : Neumann S u)
    (hM : 0 < M) (hp : ∀ x ∈ S, 0 < u x) (hl : ∀ x ∈ S, lap u x ≤ M*u x) :
    ∀ x ∈ closure S, 0 < u x := by
  obtain ⟨f,hf,_,hd⟩ := d.definer
  obtain ⟨K,ε,hK,hε,hb⟩ := collar_constants d hM hf hd hu.1.continuousOn hp
  let v : Field := fun x => Real.exp (-K*f x)
  have hv : ContDiff ℝ ∞ v := (contDiff_const.mul hf.smooth).exp
  suffices ∀ x ∈ closure S, (ε • v - u) x ≤ 0 from fun x hx =>
    (mul_pos hε (Real.exp_pos _)).trans_le (sub_nonpos.mp (this _ hx))
  apply d.strict_max (classical_sub (classical_of_smooth (hv.const_smul ε).contDiffOn) hu)
  · intro x hx hs
    have hw : u x < ε * Real.exp (-K*f x) := sub_pos.mp hs
    have ht := mul_le_mul_of_nonneg_left (hb _ hx hw)
      (mul_pos hε (Real.exp_pos (-K*f x))).le
    erw [lap_sub ((hv.const_smul ε).of_le (by simp)).contDiffAt
      (hu.2.contDiffAt (d.opened.mem_nhds hx)),lap_smul,Pi.smul_apply,smul_eq_mul,
      collar_lap hf.smooth]
    linarith only [hl x hx,ht,mul_lt_mul_of_pos_left hw hM]
  intro x hx _
  refine ⟨f,hd x hx,?_⟩
  have hv' := (hv.differentiable (by simp) x).differentiableWithinAt (s:=closure S)
  have he := (hv'.hasFDerivWithinAt.const_smul ε).sub
    (hu.1.differentiableOn (by simp) _ hx.1).hasFDerivWithinAt
  erw [he.fderivWithin (d.unique _ hx.1),sub_apply,normal_zero hn hx (hd _ hx),sub_zero,
    smul_apply,smul_eq_mul]
  exact mul_neg_of_pos_of_neg hε (collar_out d hf.smooth hK hx (hd _ hx))

theorem Domain.strong_neumann (d : Domain S) (hc : IsConnected S)
    (hu : ContDiffOn ℝ ∞ u (closure S)) (hn : Neumann S u)
    (h₀ : ∀ x ∈ S, 0 ≤ u x) (hv : ContinuousOn V (closure S))
    (he : ∀ x ∈ S, lap u x ≤ V x*u x) :
    EqOn u 0 (closure S) ∨ ∀ x ∈ closure S, 0 < u x := by
  obtain ⟨B,hB⟩ := d.compact.exists_bound_of_continuousOn hv
  have hM : 0 < max 1 B := zero_lt_one.trans_le (le_max_left ..)
  have hl (x) (hx : x ∈ S) : lap u x ≤ max 1 B*u x :=
    (he _ hx).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hB x (subset_closure hx)).trans (le_max_right ..))) (h₀ _ hx))
  exact (d.strong_interior hc hu hM h₀ hl).imp_right
    (fun hp => d.collar_positive (classical_of_smooth hu) hn hM hp hl)

open Tangential.Geometry

namespace Positive
variable {g : Geometry} {h a : ℝ} {A : ℝ → Field} (s : Positive g A h a)

include s
lemma strict (hu : g.Solution h u) :
    g.equal u (A h) ∨ ∀ x ∈ g.closed, 0 < deficit A h u x := by
  have hw := deficit_solution s.geo s.sol hu
  have hs : ContDiffOn ℝ ∞ (deficit A h u) g.closed :=
    ((s.sol.smooth s.geo).sub (hu.smooth s.geo)).div_const _
  have hb : ContinuousOn (g.Bh A h) g.closed :=
    (s.sol.2.1.1.continuousOn.sub s.geo.smooth_p.continuousOn).div_const _
  have hv : ContinuousOn (fun x => 2*g.Bh A h x/h^2) g.closed :=
    (continuousOn_const.mul hb).div_const _
  have he := s.dom.strong_neumann s.geo.connected hs hw.2.2.1
    (fun x hx => s.nonneg hu x (subset_closure hx)) hv (fun x hx => by
      have hr := hw.2.2.2 x hx
      unfold Geometry.residual at hr
      rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos s.hp)]
      linarith only [hr,sq_nonneg (deficit A h u x)])
  apply he.imp_left
  intro hzero x hx
  have hz : (A h x - u x)/h = 0 := hzero hx
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right s.hp.ne')).symm

end Positive

end Tangential.Wall
