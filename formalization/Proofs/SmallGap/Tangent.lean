module
public import Proofs.SmallGap.Control
public import Proofs.Local.Physical

/-! On the analytic branch the divided derivative converges in the mass norm by the angular kinetic identity. -/
@[expose] public noncomputable section
namespace Tangential.SmallGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open EvenGap
open Galerkin Galerkin.Frame

variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}

lemma kinetic_id {x : H c.LStar} (hc : Core c.LStar (b.B x)) :
    b.kinetic x = pair (some c.LStar) (dy (b.B x)) (dy (b.B x)) := by
  rw [kinetic,← k_pair b.pos hc hc]
  have hh := b.angularOp_input ⟨_,hc⟩
  rw [b.represented hc] at hh
  rw [hh,pair_of_ae (b.R_ae _) (D.ae _)]

lemma close_of_tendsto {ι : Type} {l : Filter ι} {x : ι → H c.LStar}
    (h : Tendsto x l (𝓝 (b.tone 1))) (he : ∀ᶠ i in l, Core c.LStar (b.B (x i))) :
    Close c l (fun i => dy (b.B (x i))) := by
  refine ⟨he.mono (fun _ hi => hi.second.l2),?_⟩
  have ht := (tendsto_const_nhds (x:=b.tone 1)).sub h
  rw [sub_self] at ht
  have hu := ((b.kinetic_analytic 0).continuousAt.tendsto.comp ht).sqrt
  rw [show b.kinetic 0 = 0 by simp [kinetic],Real.sqrt_zero] at hu
  refine hu.congr' ?_
  filter_upwards [he] with i hi
  have hy := b.lines.harmonic_core 1
  have hv : (b.B (b.tone 1 - x i) : Field) = c.harmonic 1 - b.B (x i) := by
    rw [map_sub]
    change (b.B (b.tone 1) : Field) - _ = _
    rw [b.tone_B]
  have hc : Core c.LStar (b.B (b.tone 1 - x i)) := hv.symm ▸ hy.sub hi
  change √(b.kinetic (b.tone 1 - x i)) = _
  rw [kinetic_id hc,hv,dy_sub hy.diff hi.diff,pair_self]
  rfl

def input (g : ℝ → H c.LStar) (β : Line) (k : ℝ) :=
  g (c.normalizer * Real.sqrt (β k))

lemma expand (b : Frame c c.LStar) (g : ℝ → H c.LStar) (a : ℝ) :
    (b.B (b.signedPoint g a) : Field) = liftLine c.w₀ +
      (c.normalizer*a) • (b.B (g (c.normalizer*a)) : Field) := by
  rw [signedPoint,wavePoint,map_add,map_smul,← b.linePoint_B]
  rfl

lemma tangent (hg : b.Branch g) (h : b.Law g d γ) (hb : Parameter c d γ β) :
    Close c (𝓝[<] c.kStar) (fun k => dy (b.B (input (c:=c) g β k))) ∧
    ∀ᶠ k in 𝓝[<] c.kStar,
      ∃ a : ℝ, a ≠ 0 ∧ dy (b.B (b.signedPoint g (Real.sqrt (β k)))) =
        a • dy (b.B (input (c:=c) g β k)) := by
  have he : ∀ᶠ k in 𝓝[<] c.kStar, Core c.LStar (b.B (input (c:=c) g β k)) := by
    filter_upwards [hg.family_solutions h hb] with k hk
    have hc := (b.angles_core (b.signedPoint g (Real.sqrt (β k)))).mp
      (hk.2.2.2.2.2.1.core b.lines hk.1)
    have hw := b.lines.positive_line.core b.lines.isUpper (T:=c.LStar) rfl
    rw [expand] at hc
    have ht := (hc.sub hw).smul (c.normalizer * Real.sqrt (β k))⁻¹
    rw [add_sub_cancel_left,inv_smul_smul₀ (mul_pos b.lines.normalizer_pos hk.2.1).ne'] at ht
    exact ht
  refine ⟨close_of_tendsto ?_ he,?_⟩
  · have ht := hg.analytic.continuousAt.tendsto.comp ((normalized_limit c).comp hb.sqrt_tendsto)
    rw [hg.value] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  filter_upwards [he,hg.family_solutions h hb] with k hi hk
  have hw := b.lines.positive_line.core b.lines.isUpper (T:=c.LStar) rfl
  refine ⟨_,(mul_pos b.lines.normalizer_pos hk.2.1).ne',?_⟩
  unfold input at hi ⊢
  rw [expand,dy_add hw.diff (hi.smul _).diff,dy_line,zero_add,dy_smul]

end Tangential.SmallGap

