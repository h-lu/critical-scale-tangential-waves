module
public import Proofs.ModeDecay.Comparison

/-! Outside any fixed collar the relative amplitude is smaller than any prescribed exponential. -/
@[expose] public noncomputable section
namespace Tangential.ModeDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall TubeSource TubeWeak
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C D B M k r δ η : ℝ} {f V u R : Field} {w : Deformation.Double}
  {A : ℝ → Field} {cell : Cells}


lemma away (hg : g.Admissible) (hδ : 0 < δ) :
    ∃ r > 0, ∀ x ∈ g.Ω, δ < |g.q x| → r < g.distCurve x := by
  obtain ⟨Q,hQ,hu⟩ := Blowup.q_upper hg
  refine ⟨min g.r₀ (δ/(Q+1)),lt_min hg.tubular.1 (by positivity),fun x hx ht => ?_⟩
  by_contra! he
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  apply ht.not_ge
  apply (hu _ ⟨subset_closure hx,h₁⟩).trans
  apply (mul_le_mul_of_nonneg_left h₂ hQ).trans
  exact (mul_le_mul_of_nonneg_right (show Q ≤ Q+1 by linarith) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity : Q+1 ≠ 0))

lemma threshold (hg : g.Admissible) (hc : 0 < c) (hδ : 0 < δ) (C L : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ V, Walls g h V c C → ∀ x ∈ g.Ω, δ < |g.q x| →
      2 * √h < g.distCurve x ∧ L ≤ V x := by
  obtain ⟨r,hr,ht⟩ := away hg hδ
  have ht₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (by exact tendsto_id)
  have h₁ := ht₀.sqrt.const_mul 2
  have h₂ := ht₀.const_mul (L+C)
  simp only [sqrt_zero,mul_zero] at h₁ h₂
  filter_upwards [Wall.Jet.small_one,h₁.eventually (gt_mem_nhds hr),
    h₂.eventually (ge_mem_nhds (mul_pos hc hr))] with h hh hs hv V hw x hx hq
  have hd := ht x hx hq
  refine ⟨lt_trans hs hd,le_trans ?_ (hw.lower x hx)⟩
  rw [le_sub_iff_add_le,le_div_iff₀ hh.1]
  exact le_trans hv (mul_le_mul_of_nonneg_left hd.le hc.le)

theorem exterior (hg : g.Admissible) (hc : 0 < c) (C : ℝ) (hr : 0 < r) (hM : 0 < M) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ {R V η w f}, ClassicalMode g h R V η w f → Walls g h V c C →
      ∀ B > 0, (∀ x ∈ g.closed, |f x| ≤ B) → ∀ x ∈ g.closed, r ≤ g.distCurve x →
        |f x| ≤ B * exp (-M/h) := by
  obtain ⟨b⟩ := Decay.weight hg
  let δ := b.a*r/2
  have hδ : 0 < δ := half_pos (mul_pos b.pos hr)
  let k := (M+1)/δ
  have hk : 0 < k := by unfold k; positivity
  have hδk : δ * k = M+1 := mul_div_cancel₀ _ hδ.ne'
  filter_upwards [threshold hg hc hδ C (1+k^2*b.K),Wall.Jet.small_one,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hk)]
    with h ht hh he R V η w f m hw B hB hl x hx hd
  have hD := mul_pos hB (exp_pos (δ / (h/k) + 1))
  apply (comparison b m hk he hD hB hl (ht V hw) rfl x hx).trans
  apply (b.tail (div_pos hh.1 hk) hD x hx).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.le
  apply exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd b.pos.le) hk.le
  have hp := hh.1
  field_simp
  unfold δ at *
  linarith only [hm,hh.2,hδk]

end Tangential.ModeDecay
