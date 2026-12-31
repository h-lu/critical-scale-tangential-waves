module
public import Proofs.Local.Residual

/-! Selection of the crest by one point comparison, and uniform
transfer of the three-mode gap to the nonlinear potential. -/
public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {δ : ℝ}
  (hg : b.Branch g)
include hg

lemma Branch.crest : ∀ᶠ a in 𝓝 (0:ℝ), 0 < a → b.profile g a (0,Real.pi) < b.profile g a (0,0) := by
  let u := fun a => c.normalizer • b.angles (g (c.normalizer*a))
  have hu (z : ℝ) : Tendsto (fun a => u a (0,z)) (𝓝 0) (𝓝 (c.φ 0 * Real.cos z)) := by
    have ht := (b.at_point (stretchPt c.kStar⁻¹ (0,z))).tendsto (b.tone 1)
    have he : c.normalizer • b.angles (b.tone 1) = tensor c.φ Real.cos := by
      rw [angles_eq,b.tone_B,b.lines.first_stretch]
    rw [show c.φ 0 * Real.cos z = (c.normalizer • b.angles (b.tone 1)) (0,z)
      from congrFun he.symm (0,z)]
    have hh := hg.analytic.continuousAt.tendsto.comp (normalized_limit c)
    rw [hg.value] at hh
    exact (ht.comp hh).const_mul _
  have hl : c.φ 0 * Real.cos Real.pi < c.φ 0 * Real.cos 0 := by
    rw [Real.cos_pi,Real.cos_zero]
    linarith only [b.lines.phi_pos 0]
  filter_upwards [(hu Real.pi).eventually_lt (hu 0) hl] with a ha hp
  have he : b.profile g a = liftLine c.w₀ + a • u a := by
    unfold u
    rw [profile,signedPoint,wavePoint,map_add,b.angles_line,map_smul,
      mul_comm c.normalizer a,mul_smul]
  rw [he]
  exact add_lt_add_right (mul_lt_mul_of_pos_left ha hp) _

lemma Branch.uniform (hδ : 0 < δ) : ∀ᶠ a in 𝓝 (0:ℝ), ∀ p : Pt,
    |b.B (b.signedPoint g a) p - c.w₀ p.1| < δ := by
  have ht := ((b.B.continuous.tendsto _).comp hg.point_limit).sub
    (tendsto_const_nhds (x:=b.B b.linePoint))
  rw [sub_self] at ht
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))] with a ha p
  have hh := (b.B (b.signedPoint g a)-b.B b.linePoint).norm_coe_le_norm p
  change ‖b.B (b.signedPoint g a) p - b.B b.linePoint p‖ ≤ _ at hh
  rw [b.linePoint_B,Real.norm_eq_abs] at hh
  exact hh.trans_lt ha

theorem Branch.gap : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in 𝓝 (0:ℝ), ∀ k : ℝ, 0 < k →
    c.a ≤ 2*k^2 → PositiveCell c.upper (stretch k (b.profile g a)) →
    ThreeGap (some (tau/k)) (c.U (stretch k (b.profile g a))) δ := by
  obtain ⟨ε,hε,he⟩ := b.lines.three_gap
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hg.uniform (show 0 < ε/4 by positivity)] with a ha k hk hk' hw
  have heq : tau / (tau/k) = k := by field_simp [tau_pos.ne']
  refine (he _ (div_pos tau_pos hk) (by rwa [heq])).perturb b.lines.2.1.lift
    ((b.lines.matched_iff _).mpr (.inr hw)) ?_
  intro p
  rw [profile,b.angles_physical]
  have h := (abs_lt.mp (ha (p.1,k/c.kStar*p.2))).2
  simp only [stretch_apply,Cells.U,liftLine,Pi.sub_apply,Cells.w₀] at h ⊢
  linarith only [h]

end Tangential.Galerkin.Frame
