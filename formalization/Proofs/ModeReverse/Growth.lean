module
public import Proofs.ModeReverse.Control

/-! Apply the frozen growth theorem without changing the continuous representative. -/
@[expose] public noncomputable section
namespace Tangential.ModeReverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data ModeWeak ModeWeight

variable {c : Cells} {f u r R W φ : Field} {a η : ℝ} {σ : Line}

open GrowingWeak GrowingODE

variable {b B : ℝ}

structure Limit (c : Cells) (W R : Field) (η : ℝ) (f : Field) : Prop where
  planar : c.Planar
  matched : Matched (c.U W)
  axis : Direction c W R
  parameter : η ∈ Icc (0:ℝ) 1
  localJets : ∃ a > 0, Member a f ∧ Member a (reflect R f)
  weak : WeakZero c W R η (jet f,jet (reflect R f))

namespace Limit

variable (k : Limit c W R η f)
include k

lemma reverse : Limit c (rev W) (rev R) η (rev f) := by
  obtain ⟨a,ha,hf,hu⟩ := k.localJets
  exact ⟨k.planar,ModeReverse.matched k.planar.1 k.matched,direction k.planar k.matched k.axis,
    k.parameter,⟨a,ha,member hf,member hu⟩,reversed ha hf hu
      (coefficients k.planar k.matched k.axis).2 k.weak⟩

lemma rate_pos (hσ : Rate c σ) : 0 < σ (c.stress W 0) :=
  hσ.pos _ (ModeWeight.range k.planar k.matched)

lemma conclusion (hσ : Rate c σ) (ha : 0 < a)
    (hb : ∀ p, |f p| ≤ exp (σ (c.stress W 0)*|p.2| + (B-a*|p.1|))) :
    GrowthConclusion R f η (σ (c.stress W 0)) := by
  have hd := absolute ha (f:=f) (val k.weak.1) (k.rate_pos hσ).le hb
  obtain ⟨u,hu,he,hh⟩ := hσ.growth W R k.matched k.axis η k.parameter _ k.weak hd
  obtain ⟨_,_,hf,_⟩ := k.localJets
  exact ((hu.continuous.ae_eq_iff_eq volume hf.reg.continuous).mp he : u = f) ▸ hh

lemma exclude (hσ : Rate c σ) (ha : 0 < a)
    (hb : ∀ p, |f p| ≤ exp (σ (c.stress W 0)*p.2 + (B-a*|p.1|))) : False := by
  have hs := (k.rate_pos hσ).le
  have hg := k.conclusion (B:=B) hσ ha (fun p => (hb p).trans (exp_le_exp.mpr
    (add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) hs) _)))
  exact hg.2.1 (forward ha (val k.weak.1) hs hb)

lemma exclude_back (hσ : Rate c σ) (ha : 0 < a)
    (hb : ∀ p, |f p| ≤ exp (-(σ (c.stress W 0)*p.2) + (B-a*|p.1|))) : False := by
  refine k.reverse.exclude (B:=B) hσ ha (fun p => ?_)
  rw [ModeReverse.stress k.planar.1 k.matched]
  simpa only [rev,mul_neg,neg_neg] using hb (p.1,-p.2)

end Limit

end Tangential.ModeReverse
