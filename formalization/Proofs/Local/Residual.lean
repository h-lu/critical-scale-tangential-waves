module
public import Proofs.Local.Tangent

/-! Positive energy of the amplitude derivative. The forcing is of
order two and its squared mass is strictly smaller than the gap
times the energy for every sufficiently small nonzero amplitude. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d : Line} {γ δ : ℝ}
  (hg : b.Branch g) (h : b.Law g d γ)
include hg h

lemma Branch.residual (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0:ℝ), a ≠ 0 →
      let x := b.signedPoint g a
      let y := deriv (b.signedPoint g) a
      let z := (a*fall c d a) • b.angularOp x
      0 < ⟪b.R y,z⟫ ∧ ⟪z,z⟫ < δ * ⟪b.R y,z⟫ := by
  let p := fun a => b.R (deriv (b.signedPoint g) a)
  let q := fun a => fall c d a • (c.normalizer • b.angularOp (g (c.normalizer*a)))
  have hp : ContinuousAt p 0 := b.R.continuous.continuousAt.comp hg.point_analytic.deriv.continuousAt
  have hg' : ContinuousAt (fun a => g (c.normalizer*a)) 0 := by
    simpa [ContinuousAt,Function.comp_def] using
      hg.analytic.continuousAt.tendsto.comp (normalized_limit c)
  have hq : ContinuousAt q 0 := h.fall_positive.1.continuousAt.smul
    ((b.angularOp.continuous.continuousAt.comp hg').const_smul c.normalizer)
  have hc : ContinuousAt (fun a => ⟪p a,q a⟫) 0 := hp.inner hq
  have hm : 0 < ⟪p 0,q 0⟫ := by
    unfold p q
    rw [hg.tangent_zero,mul_zero,hg.value,map_smul,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,← kinetic,b.kinetic_tone]
    have := h.fall_positive.2
    have := b.lines.normalizer_pos
    have := b.lines.a_pos
    positivity
  have ht : ContinuousAt (fun a : ℝ => a^2*⟪q a,q a⟫) 0 :=
    (continuousAt_id.pow 2).mul (hq.inner hq)
  have hlt : ∀ᶠ a in 𝓝 (0:ℝ), a^2*⟪q a,q a⟫ < δ*⟪p a,q a⟫ :=
    ht.eventually_lt (continuousAt_const.mul hc)
      (by simpa using mul_pos hδ hm)
  filter_upwards [hc.eventually (lt_mem_nhds hm),hlt] with a ha hs hn
  have he : (a*fall c d a) • b.angularOp (b.signedPoint g a) = a^2 • q a := by
    unfold q signedPoint wavePoint
    rw [map_add,b.linePoint_K,zero_add,map_smul,smul_smul,smul_smul,smul_smul]
    congr 1
    ring
  change 0 < ⟪p a,_⟫ ∧ _ < δ * ⟪p a,_⟫
  rw [he,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right (q a) (q a) (a^2),mul_left_comm δ]
  exact ⟨mul_pos (sq_pos_of_ne_zero hn) ha,mul_lt_mul_of_pos_left hs (sq_pos_of_ne_zero hn)⟩

theorem Branch.soft (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 (0:ℝ), a ≠ 0 → ∀ r L : ℝ, 0 < r → r*L = c.LStar →
      r^2-1 = a^2*drift c d a →
      let x := b.signedPoint g a
      PositiveCell c.upper (stretch r (b.B x)) →
      ∃ u, SoftDirection (some L) (c.U (stretch r (b.B x))) δ u := by
  filter_upwards [hg.residual h hδ,hg.tangent h,hg.signed_equation h] with a ha ht he hn r L hr hl hs x hw
  have heq : b.equationMap r (b.signedPoint g a) = 0 := by
    rw [equationMap,principal_apply,hs,he,sub_self]
  have hx := b.solution_core hr hl heq
  exact ⟨_,b.soft_direction hr hl hx hw (hx.angular.smul (a*fall c d a))
    ((Lp.coeFn_smul ..).trans ((b.angular_ae hx).const_smul _)) (ht r hs)
    (ha hn).1 (ha hn).2⟩

end Tangential.Galerkin.Frame
