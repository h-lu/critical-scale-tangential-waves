module
public import Proofs.PairEnds.Reading

/-! The two orientations of the limiting section of a pair of distinct cells. -/
@[expose] public noncomputable section
namespace Tangential.PairEnds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeWeight

variable {c : Cells} {W V f : Field} {σ : Line} {a ν C k x y t : ℝ}

lemma one (hc : c.Planar) (hσ : Rate c σ) (h₀ : c.μ/√c.v₀ < σ 0)
    (hw : Matched (c.U W)) (hv : Matched (c.U V))
    (he : k • f = c.normalized W - c.normalized V) {d : ℝ} (hd : 0 < d)
    (hb : ∀ p, |f p| ≤ exp (σ (c.stress W 0)*p.2+(C-d*|p.1|))) : W = V := by
  have hr := sqrt_pos.mpr hc.1.v₀_pos
  refine (fast hc.1 he hd hb).equal hc hw hv
    (mul_pos (hσ.pos _ (ModeWeight.range hc hw)) hr) (fun h => ?_)
  rw [h]
  exact (div_lt_iff₀ hr).mp h₀

theorem detected (hc : c.Planar) (hσ : Rate c σ) (h₀ : c.μ/√c.v₀ < σ 0)
    (hw : Matched (c.U W)) (hv : Matched (c.U V)) (h : W ≠ V)
    (he : k • f = c.normalized W - c.normalized V) :
    ForcedLimit.Detected (σ (c.stress W 0)) f := by
  intro d hd C _
  refine ⟨fun hb => h (one hc hσ h₀ hw hv he hd hb),fun hb => ?_,read hc.1 hw hv h he⟩
  have hr : k • Data.rev f = c.normalized (Data.rev W) - c.normalized (Data.rev V) := by
    rw [ModeReverse.normalized,ModeReverse.normalized]
    exact congrArg Data.rev he
  have hh := one hc hσ h₀ (ModeReverse.matched hc.1 hw)
    (ModeReverse.matched hc.1 hv) hr hd (C:=C) (fun p => by
      rw [ModeReverse.stress hc.1 hw]
      simpa only [Data.rev,mul_neg,neg_neg] using hb (p.1,-p.2))
  exact h (by simpa only [ModeReverse.invol] using congrArg Data.rev hh)

end Tangential.PairEnds
