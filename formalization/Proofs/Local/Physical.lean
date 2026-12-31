module
public import Proofs.Local.Crest

/-! For the signed branch, select the positive half and obtain the
physical wave and its exact null space and index on one period. -/
public noncomputable section
namespace Tangential
open Set Filter Galerkin
open scoped Topology
variable {c : Cells} {k : ℝ} {f : Field}

lemma half_length (hk : 0 < k) : k*(tau/k/2) = Real.pi := by
  rw [← mul_div_assoc,mul_div_cancel₀ _ hk.ne',tau]
  ring

lemma EvenZ.stretch (hf : EvenZ f) (k : ℝ) : EvenZ (Tangential.stretch k f) := by
  intro s z
  rw [stretch_apply,stretch_apply,mul_neg,hf s]

lemma Wave.angle_decreasing (hk : 0 < k) (hw : Wave c.upper (stretch k f) (tau/k)) :
    ∀ s, ∀ α ∈ Ioo 0 Real.pi, dy f (s,α) < 0 := by
  intro s α hα
  have h1 : α/k ∈ Ioo 0 (tau/k/2) := by
    refine ⟨div_pos hα.1 hk,?_⟩
    rw [div_lt_iff₀ hk,mul_comm,half_length hk]
    exact hα.2
  have h2 := hw.2.2.2.2 s (α/k) h1
  rw [dy_stretch,Pi.smul_apply,smul_eq_mul,stretch_apply,mul_div_cancel₀ _ hk.ne'] at h2
  exact neg_of_mul_neg_right h2 hk.le

namespace Galerkin.Frame
variable {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}
  (hg : b.Branch g) (h : b.Law g d γ)
include hg h

theorem Branch.physical (hr : c.RankBounds) :
    ∀ᶠ a in 𝓝 (0:ℝ), 0 < a → ∀ k : ℝ, 0 < k → c.a ≤ 2*k^2 →
      k^2 = c.a+a^2*d (a^2) →
      let W := stretch k (b.profile g a)
      Wave c.upper W (tau/k) ∧ IndexKernel (some (tau/k)) (c.U W) W 1 := by
  obtain ⟨δ,hδ,hgap⟩ := hg.gap
  filter_upwards [hg.soft h hδ,hgap,hg.crest,hg.profile_even,hg.profile_solves h]
    with a hsoft hgap' hcrest hev hs ha k hk hb he
  let W := stretch k (b.profile g a)
  obtain ⟨hp,hp'⟩ := hs k hk he
  have hL := div_pos tau_pos hk
  have ht : k*(tau/k) = tau := mul_div_cancel₀ _ hk.ne'
  have hc := b.lines
  have hW : PositiveCell c.upper W := ⟨hp.physical hk,
    ((hp.core hc hk).stretch ht).decay.bounded,fun p => hp' (stretchPt k p)⟩
  have hallowed : Allowed (some (tau/k)) W := ⟨hL,hp.2.1.stretch ht⟩
  have hpeak : W (0,tau/k/2) < W (0,0) := by
    unfold W
    rw [stretch_apply,stretch_apply,half_length hk,mul_zero]
    exact hcrest ha
  have hvar : Varies W := ⟨0,_,_,hpeak.ne⟩
  have hsep : ∃ u, SoftDirection (some (tau/k)) (c.U W) δ u := by
    have hv : W = stretch (k/c.kStar) (b.B (b.signedPoint g a)) := b.angles_physical _ _
    rw [hv] at hW ⊢
    exact hsoft ha.ne' _ _ (div_pos hk hc.kStar_pos) (hc.ratio_period hk) (speed_shift hc he) hW
  obtain ⟨u,hu⟩ := hsep
  have hm : LowModes (some (tau/k)) (c.U W) (dy W) :=
    ⟨(hc.matched_iff _).mpr (.inr hW),hW.dy_mode hc.isUpper hallowed
      (show FiniteEnds (some (tau/k)) W from hL),hvar.dy_ne (hW.1.1.differentiable (by decide)),
      δ,u,hgap' k hk hb hW,hu⟩
  exact ⟨hm.wave hc hr hW hallowed (hev.stretch k) hpeak,hm.spectrum hc hW hallowed⟩

theorem Branch.physical_family (hr : c.RankBounds) (hb : Parameter c d γ β) :
    ∀ᶠ k in 𝓝[<] c.kStar, let W := stretch k (b.family g β k)
      Wave c.upper W (tau/k) ∧ IndexKernel (some (tau/k)) (c.U W) W 1 := by
  have ht : ∀ᶠ k in 𝓝 c.kStar, c.a < 2*k^2 :=
    (show Continuous (fun k : ℝ => 2*k^2) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by dsimp only; rw [b.lines.kStar_sq]; linarith only [b.lines.a_pos]))
  filter_upwards [hg.family_solutions h hb,mem_nhdsWithin_of_mem_nhds
    (ht.and (hb.sqrt_tendsto.eventually (hg.physical h hr)))] with k hk hs
  exact hs.2 hk.2.1 k hk.1 hs.1.le hk.2.2.2.1

end Galerkin.Frame
end Tangential
