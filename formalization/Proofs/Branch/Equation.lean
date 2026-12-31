module
public import Proofs.Branch.Chart

/-! Reflection removes the sine equation and the scalar frequency
correction cancels the cosine equation exactly. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar}
variable (hg : b.Branch g)
include hg

lemma Branch.reflect : ∀ᶠ a in 𝓝 (0:ℝ), b.act .reverse (g a) = g a := by
  have he := b.parity_reverse.cos
  rw [one_smul] at he
  have ht : Tendsto (fun a => b.act .reverse (g a)) (𝓝 (0:ℝ)) (𝓝 (b.tone 1)) := by
    have h := ((b.act .reverse).continuous.tendsto _).comp hg.analytic.continuousAt.tendsto
    rwa [hg.value,he] at h
  filter_upwards [hg.root,(tendsto_id.prodMk_nhds ht).eventually hg.unique] with a ha hu
  exact (hu (by simpa using (b.chart_turn ha b.parity_reverse).1)).symm

lemma Branch.half : ∀ᶠ a in 𝓝 (0:ℝ),
    g (-a) = - b.act (.rotate (c.LStar/2)) (g a) ∧ b.tune (g (-a)) = -b.tune (g a) := by
  let u := Turn.rotate (c.LStar/2)
  have he : b.act u (b.tone 1) = -b.tone 1 := by simpa using b.parity_half.cos
  have ht : Tendsto (fun a => -b.act u (g a)) (𝓝 (0:ℝ)) (𝓝 (b.tone 1)) := by
    have h := (((b.act u).continuous.tendsto _).comp hg.analytic.continuousAt.tendsto).neg
    rwa [hg.value,he,neg_neg] at h
  have hn : Tendsto (fun a : ℝ => -a) (𝓝 (0:ℝ)) (𝓝 0) := by simpa using
    (tendsto_id.neg : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 (-0)))
  filter_upwards [hg.root,(hn.prodMk_nhds ht).eventually hg.unique] with a ha hu
  obtain ⟨h₁,h₂⟩ := b.chart_turn ha b.parity_half
  rw [neg_one_mul,neg_one_smul] at h₁
  have hh : g (-a) = -b.act u (g a) := hu h₁
  exact ⟨hh,by rw [hh]; simpa using h₂⟩

lemma Branch.tune_zero : b.tune (b.tone 1) = 0 := by
  have h := hg.half.self_of_nhds.2
  rw [neg_zero,hg.value] at h
  exact eq_zero_of_neg_eq h.symm

omit hg in
lemma even_mode_zero {y : H c.LStar} (he : b.act .reverse y = y) : b.modeFunc (-1) y = 0 := by
  have h := b.mode_act b.parity_reverse.sin b.parity_reverse.second y
  rw [he,neg_one_mul] at h
  exact eq_zero_of_neg_eq h.symm

omit hg in
lemma chart_solve {a : ℝ} {x : H c.LStar} (ha : b.chartEq (a,x) = 0)
    (he : b.act .reverse x = x) : b.J b.linePoint x = a • b.forcing x := by
  have ho : b.offMode (b.forcing x) = b.forcing x := by
    have h₁ : b.modeFunc 1 (b.forcing x) = 0 := by
      rw [forcing,map_sub,map_smul,b.mode_K (Or.inl rfl),b.chart_phase ha (Or.inl rfl),
        ite_eq_left rfl,mul_one,tune,smul_eq_mul,div_mul_cancel₀ _ b.lines.a_pos.ne',sub_self]
    have h₂ : b.modeFunc (-1) (b.forcing x) = 0 := by
      apply even_mode_zero
      rw [forcing,map_sub,map_smul,← b.act_prod,← b.act_angular,he]
    change b.forcing x - b.resonance (b.forcing x) = _
    rw [resonance_apply,h₁,h₂,zero_smul,zero_smul,zero_add,sub_zero]
  nth_rw 1 [(b.chart_iff _ _).mp ha]
  rw [map_add,map_smul,b.J_tone (Or.inl rfl),zero_add,correct,b.J_response,ho]

omit hg in
lemma expand_equation (b : Frame c c.LStar) (x : H c.LStar) (r a : ℝ) :
    b.equationMap r (b.linePoint + a • x) =
      a • (b.J b.linePoint x + (r^2-1) • b.angularOp x - a • b.prod x x) := by
  simp only [equationMap,principal_apply,J_apply,map_add,map_smul,add_apply,smul_apply,
    b.linePoint_eq,b.linePoint_K,b.prod_comm x b.linePoint]
  module

def wavePoint (b : Frame c c.LStar) (g : ℝ → H c.LStar) (a : ℝ) :=
  b.linePoint + a • g a

lemma Branch.solve : ∀ᶠ a in 𝓝 (0:ℝ), ∀ r : ℝ, r^2 = 1+a*b.tune (g a) →
    b.equationMap r (b.wavePoint g a) = 0 := by
  filter_upwards [hg.root,hg.reflect] with a ha he r hr
  rw [wavePoint,b.expand_equation,hr,add_sub_cancel_left,chart_solve ha he,forcing]
  module

end Tangential.Galerkin.Frame

