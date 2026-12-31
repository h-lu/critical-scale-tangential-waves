module
public import Proofs.GrowingSym.Classical

/-! At a stationary section the conserved pairing is a single normal integral. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data
open GrowthGap GrowthWeight

variable {c : Cells} {W D R U V : Field} {ν z : ℝ} {u : Jet}

lemma crest_exists (hc : c.Planar) (hw : PositiveCell c.upper W) (hv : Varies W)
    (hr : Direction c W R) : ∃ z, proj R (dy (c.normalized W)) z = 0 := by
  obtain ⟨X,A,x,hX,_,rfl,_⟩ := representative hc ((hc.1.matched_iff _).mpr (.inr hw)) hv hr
  have hd := ((hX.cell hc).1.1.differentiable (by decide))
  have hz : c.unitScale * (-x/c.unitScale) + x = 0 := by
    rw [mul_div_cancel₀ _ hc.1.unitScale_pos.ne',neg_add_cancel]
  refine ⟨-x/c.unitScale,?_⟩
  rw [LiftGap.translated hc.1 hw,dy_shift hd]
  simp [proj,Pi.smul_apply,dilate,shift,hz,(hX.even hc).dy_zero hd]

lemma slope (a : Translation V R U) (hz : proj R U z = 0) (s : ℝ) :
    dy U (s,z) = deriv (proj R U) z * R (s,z) := by
  simpa only [hz,zero_mul,add_zero] using a.slope (s,z)

lemma at_crest (a : Translation V R U) (hz : proj R U z = 0)
    (h : Reduced V R 1 u) (k : Realizes V R 1 u D) :
    bracket R U 1 u z = -proj (dy U) D z := by
  rw [bracket,hz,zero_mul,zero_sub,← k.projected h a.axis]
  simp only [proj,slope a hz,mul_left_comm (D _),integral_const_mul]

lemma stationary (hc : c.Lines) (hw : PositiveCell c.upper W) (ha : Allows c W R ν)
    (a : Translation (potential c W) R U) (hn : 0 ≤ ν)
    (hd : c.DifferenceField (c.normalized W) (c.normalized W) ν D)
    (hz : proj R U z = 0) (he : proj (dy U) D z = 0) : ∃ b : ℝ, D = b • U := by
  have hh := hd.higher hc (hc.normalized hw) (hc.normalized hw) hn 1
  have hl : lap D = potential c W * D := by rw [GrowingPoint.potential_eq,hd.eq]
  have h := reduced a hh hl
  have k : Realizes (potential c W) R 1 (jet D) D := realizes hh hl
  refine rigidity hc hw ha (right_mem_Icc.mpr zero_le_one) h k a (controlled hh hn) ?_
  ext t
  rw [constant h k a t z,at_crest a hz h k,he,neg_zero,Pi.zero_apply]

end Tangential.GrowingSym

