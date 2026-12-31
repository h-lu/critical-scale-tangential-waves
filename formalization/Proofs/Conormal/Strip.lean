module
public import Proofs.Conormal.Wronskian

@[expose] public noncomputable section
namespace Tangential.Conormal
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Ends
variable {l : ℝ} {S : Set Pt} {u v : Jet} {f g : Field}

lemma strip_add (hu : StripTest S u) (hv : StripTest S v) : StripTest S (u+v) :=
  ⟨(Wall.form_add ⟨hu.1,hu.2.1⟩ ⟨hv.1,hv.2.1⟩).1,hu.2.add hv.2⟩
lemma strip_scale (hu : StripTest S u) (r : ℝ) : StripTest S (r • u) :=
  ⟨(Wall.form_smul ⟨hu.1,hu.2.1⟩ r).1,hu.2.smul r⟩

lemma zL (hf : Wall.L (slab l) f) : Wall.L (slab l) (zMul f) := by
  unfold zMul
  refine hf.of_le_mul (c:=l) (continuous_snd.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [slab_mem l] with p hp
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos hp.1]
  exact mul_le_mul_of_nonneg_right hp.2.le (norm_nonneg _)

lemma zdx (hf : Differentiable ℝ f) : dx (zMul f) = zMul (dx f) := by
  have hh : dx (Prod.snd : Field) = 0 := by ext; simp [dx]
  rw [zMul,dx_mul differentiable_snd hf,hh,zero_mul,zero_add]; rfl

lemma zdy (hf : Differentiable ℝ f) : dy (zMul f) = f + zMul (dy f) := by
  have hh : dy (Prod.snd : Field) = 1 := by ext; simp [dy]
  rw [zMul,dy_mul differentiable_snd hf,hh,one_mul]; rfl

lemma zstrip (hl : 0 < l) (hf : Core (2*l) f) : StripTest (slab l) (jet (zMul f)) := by
  have hr : ContDiff ℝ ∞ (zMul f) := contDiff_snd.mul hf.smooth
  have hb := (strip_of_cell hl (hf.form (by positivity))).2
  have hs : SquareJet (slab l) (jet (zMul f)) := by
    unfold SquareJet jet
    rw [zdx hf.diff,zdy hf.diff]
    exact ⟨zL hb.1.1,zL hb.1.2.1,hb.1.1.add (zL hb.1.2.2)⟩
  refine ⟨Wall.smooth_weak (slab_o _) (hr.of_le (by simp)).contDiffOn,
    confined_iff.mpr ⟨hs,?_⟩⟩
  rw [jet,show normalWeight*(zMul f) = zMul (normalWeight*f) by
    ext x; simp only [zMul,Pi.mul_apply]; ring]
  exact zL (confined_iff.mp hb).2

namespace Change
variable {c : Cells} {W : Field} {a : ℝ} (h : Change c W (2*l) f a)
include h
lemma smooth : ContDiff ℝ ∞ (physicalVariation W f a) :=
  h.core.smooth.add ((contDiff_snd.mul h.base.smooth.smooth).const_smul a)

lemma strip : StripTest (slab l) (jet (physicalVariation W f a)) := by
  have hg : Differentiable ℝ (zMul (dy W)) := differentiable_snd.mul h.base.smooth.diff
  rw [physicalVariation,jet_add h.core.diff (hg.const_smul _),jet_smul]
  exact strip_add (strip_of_cell h.base.pos (h.core.form h.base.wave.2.1))
    (strip_scale (zstrip h.base.pos h.base.smooth) _)

lemma slope : dy (physicalVariation W f a) =
    dy f + a • (dy W + zMul (dy (dy W))) := by
  have hg : Differentiable ℝ (zMul (dy W)) := differentiable_snd.mul h.base.smooth.diff
  rw [physicalVariation,dy_add h.core.diff (hg.const_smul _),dy_smul,zdy h.base.smooth.diff]

lemma slope_left (s : ℝ) : dy (physicalVariation W f a) (s,0) = 0 := by
  simp [h.slope,zMul,h.base.crest,h.even.dy_zero h.core.diff]

lemma slope_right (s : ℝ) :
    dy (physicalVariation W f a) (s,l) = a*l*kEnd W l s := by
  have hk := congrFun h.core.second.period (s,-l)
  rw [shift,show -l+2*l = l by ring,h.even.odd h.core.diff] at hk
  have ht : dy W (s,l) = 0 := by simpa using h.base.trough s
  simp only [h.slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ht,zMul,Pi.mul_apply,kEnd]
  linarith only [hk]
end Change

end Tangential.Conormal
