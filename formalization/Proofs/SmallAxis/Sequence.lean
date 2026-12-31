module
public import Proofs.SmallAxis.Phase

/-! Uniformity in phase for the chord to the line along the actual analytic wave branch. -/
@[expose] public noncomputable section
namespace Tangential.SmallAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates GrowingFlux
open Galerkin Galerkin.Frame

variable {c : Cells} {b : Galerkin.Frame c c.LStar} {g : ℝ → H c.LStar} {d β : Line} {γ : ℝ}

def amp (c : Cells) (β : Line) (k : ℝ) := c.normalizer * √(β k)

lemma formula {W : Field} {k : ℝ} (z : ℝ)
    (hw : W = stretch k (b.family g β k)) (ha : amp c β k ≠ 0) (s t : ℝ) :
    chord c (shift W z) (amp c β k) (s,t) =
      b.B (SmallGap.input (c:=c) g β k) (s,k/c.kStar*t + k/c.kStar*z) := by
  rw [hw,family,Galerkin.Frame.profile,b.angles_physical,SmallGap.expand]
  simp only [chord,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,shift,stretch_apply,
    Pi.add_apply,liftLine,add_sub_cancel_left,mul_add]
  exact inv_mul_cancel_left₀ ha _

lemma limits {W R : ℕ → Field} {k : ℕ → ℝ} (z : ℕ → ℝ)
    (hg : b.Branch g) (hb : Parameter c d γ β) (hk : Tendsto k atTop (𝓝[<] c.kStar))
    (hw : ∀ i, W i = stretch (k i) (b.family g β (k i)))
    (ha : ∀ i, amp c β (k i) ≠ 0)
    (hW : ∀ i, PositiveCell c.upper (W i)) (hR : ∀ i, UnitFrame (W i) (R i)) :
    ∃ a : ℕ → ℕ, Limits (fun n => shift (R (a n)) (z (a n))) c.φ := by
  have hc := b.lines
  let u i := SmallGap.input (c:=c) g β (k i)
  have hu : Tendsto u atTop (𝓝 (b.tone 1)) := by
    have ht := hg.analytic.continuousAt.tendsto.comp ((normalized_limit c).comp hb.sqrt_tendsto)
    rw [hg.value] at ht
    exact ht.comp (hk.mono_right nhdsWithin_le_nhds)
  let r i := k i / c.kStar
  have hr : Tendsto r atTop (𝓝 1) := by
    have ht := (hk.mono_right nhdsWithin_le_nhds).div_const c.kStar
    rwa [div_self hc.kStar_pos.ne'] at ht
  obtain ⟨C,hC⟩ := (b.B.continuous.continuousAt.tendsto.comp hu).norm.bddAbove_range
  choose y hy he using fun i => reduce hc.LStar_pos (r i*z i)
  obtain ⟨t,_,a,hs,ht⟩ := isCompact_Icc.tendsto_subseq hy
  let Y i := shift (W (a i)) (z (a i))
  have hp i : PositiveCell c.upper (Y i) := (hW _).shift _
  let F i := chord c (Y i) (amp c β (k (a i)))
  have eq (i s v) : F i (s,v) = b.B (u (a i)) (s,r (a i)*v + y (a i)) := by
    exact (formula _ (hw (a i)) (ha _) s v).trans
      (congrFun (he _ _ (b.period (u (a i)))) (s,r (a i)*v))
  have hB : ∀ i p, |F i p| ≤ |C|+1 := by
    rintro i ⟨s,v⟩
    rw [eq,← Real.norm_eq_abs]
    refine ((b.B (u (a i))).norm_coe_le_norm _).trans ?_
    exact (hC (mem_range_self (a i))).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
  have hh := uniform_higher (a:=fun i => amp c β (k (a i))) hc hp
    (show 0 < |C|+1 by positivity) hB 4
  refine ⟨a,AxisLimit.profile (mode hc) ?_ ?_ hh (smooth _ t) (simple hc.LStar_pos t) ?_⟩
  · intro i
    rw [chord_dy hc (hp i)]
    exact scaled_rapid (SmoothRapid.y ((hp i).higher hc.isUpper)) _
  · exact fun i => chord_frame hc (hp i) ((hR _).shift ((hW _).smooth hc.isUpper) _) (ha _)
  intro s v
  exact (harmonic (b:=b) (hu.comp hs.tendsto_atTop) (hr.comp hs.tendsto_atTop) ht s v).congr
    (fun i => (eq i s v).symm)

end Tangential.SmallAxis

