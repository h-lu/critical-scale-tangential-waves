module
public import Proofs.GrowingSym.Crest

/-! The antisymmetric component has zero conserved pairing and cannot be a nonzero translation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data
open GrowthWeight

variable {c : Cells} {W R U D : Field} {ν : ℝ}

lemma anti (h : Axial U) (D : Field) (z : ℝ) :
    proj U (affineX D (-1) 0 - D) z = 0 := by
  let f := fun s : ℝ => (D (-s,z)-D (s,z))*U (s,z)
  have he : (fun s => f (-s)) = fun s => -f s := by
    ext s
    simp only [f,neg_neg,h.even]
    ring
  have hh := integral_neg_eq_self (μ := (volume : Measure ℝ)) f
  rw [he,integral_neg] at hh
  have hf : (∫ s, f s) = 0 := by linarith only [hh]
  simpa only [proj,affineX,neg_one_mul,add_zero,Pi.sub_apply,f] using hf

theorem axial (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ha : Allows c W R ν) (a : Translation (potential c W) R (dy (c.normalized W)))
    (hn : 0 ≤ ν) (hd : c.DifferenceField (c.normalized W) (c.normalized W) ν D)
    {z : ℝ} (hz : proj R (dy (c.normalized W)) z = 0) : Axial D := by
  have h := hc.normalized hw
  have hu := (h.axial hc).dy
  obtain ⟨b,hb⟩ := stationary hc hw ha a hn ((hd.mirror hc h h).sub hd) hz (anti hu.dy D z)
  refine ⟨hd.smooth hc h h,fun s t => ?_⟩
  have h₁ := congrFun hb (s,t)
  have h₂ := congrFun hb (-s,t)
  simp only [Pi.sub_apply,affineX,neg_one_mul,add_zero,neg_neg,Pi.smul_apply,
    smul_eq_mul,hu.even] at h₁ h₂
  linarith only [h₁,h₂]

end Tangential.GrowingSym

