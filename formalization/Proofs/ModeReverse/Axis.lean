module
public import Proofs.ModeReverse.Cell

/-! The positive unit axis is determined by the first nonzero tangential jet in either orientation. -/
@[expose] public noncomputable section
namespace Tangential.ModeReverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data ModeWeak ModeWeight

variable {c : Cells} {f u r R W φ : Field} {a η : ℝ} {σ : Line}

lemma projection (R f : Field) (t : ℝ) : proj (rev R) (rev f) t = proj R f (-t) := rfl

lemma reflection (R f : Field) : reflect (rev R) (rev f) = rev (reflect R f) := rfl

lemma frame (hf : ContDiff ℝ 2 f) (hr : Frame (dy f) R) : Frame (dy (rev f)) (rev R) := by
  refine ⟨fun p => hr.pos _,fun t => hr.unit (-t),fun t => ?_⟩
  obtain ⟨a,ha,he⟩ := hr.aligned (-t)
  refine ⟨-a,fun s => ?_,fun h => ?_⟩
  · rw [rev_dy hf,ha,neg_mul]
    rfl
  obtain ⟨b,hb,hb'⟩ := he (neg_eq_zero.mp h)
  refine ⟨b,hb,fun s => ?_⟩
  rw [yy hf]
  exact hb' _

lemma varies (hv : Varies W) : Varies (rev W) := by
  obtain ⟨s,t,z,h⟩ := hv
  exact ⟨s,-t,-z,by simpa [rev]⟩

lemma direction (hc : c.Planar) (hw : Matched (c.U W)) (hr : Direction c W R) :
    Direction c (rev W) (rev R) := by
  obtain ⟨r,ht⟩ := direction_exists hc _ (matched hc.1 hw)
  suffices he : rev R = r from he.symm ▸ ht
  rcases matched_unit hc hw with rfl|rfl|⟨hs,k,hk⟩
  · rw [hr.2.2.2.2.1 rfl,ht.2.2.2.2.1 rfl]; rfl
  · rw [hr.2.2.2.2.2.1 rfl,ht.2.2.2.2.2.1 rfl]; rfl
  have hp : ContDiff ℝ 2 (c.normalized W) := by
    unfold Cells.normalized
    exact ((c2 hs).comp ((contDiff_fst.div_const _).prodMk (contDiff_snd.div_const _))).div_const _
  have h₁ := frame hp (hr.frame hk.varies)
  have h₂ := ht.frame (varies hk.varies)
  rw [normalized] at h₂
  exact h₁.unique h₂

end Tangential.ModeReverse
