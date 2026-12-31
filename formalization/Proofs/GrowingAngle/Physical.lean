module
public import Proofs.GrowingAngle.Homotopy

/-! Choice of a cone exponent and both solutions for the physical equation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAngle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingCone Data
open GrowthWeight GrowthGap

variable {c : Cells} {W D R : Field} {ν : ℝ}

lemma mode (hc : c.Lines) (hw : PositiveCell c.upper W)
    (a : Translation (potential c W) R (dy (c.normalized W)))
    (hn : Admits (c.normalized W) ν) :
    Solution c (c.normalized W) ν (dy (c.normalized W)) := by
  have h := hc.normalized hw
  obtain ⟨C,hC,hb⟩ := GrowingPoint.uniform a.rapid
  refine ⟨⟨hc,hc.rank_bounds,h,h⟩,hn,⟨c2 a.rapid.smooth,fun x => ?_,C,hC,fun x => ?_⟩,
    (h.axial hc).dy.even⟩
  · rw [a.eq,Pi.mul_apply,potential]; ring
  exact (hb x).trans (le_mul_of_one_le_right hC.le
    (one_le_exp_iff.mpr (mul_nonneg hn.1 (abs_nonneg _))))

lemma admissible_rate (hc : c.Planar) (hw : PositiveCell c.upper W) (hv : Varies W) (hr : Direction c W R)
    (ha : Allows c W R ν) (hn : 0 ≤ ν) (ht : ν < 3/2)
    (hd : c.DifferenceField (c.normalized W) (c.normalized W) ν D)
    {z : ℝ} (hz : proj R (dy (c.normalized W)) z = 0) :
    ∃ δ, Admits (c.normalized W) δ ∧ c.DifferenceField (c.normalized W) (c.normalized W) δ D := by
  obtain ⟨X,A,x,hX,_,rfl,rfl⟩ := representative hc ((hc.1.matched_iff _).mpr (.inr hw)) hv hr
  rcases hX with rfl|⟨T,hT⟩
  · exact ⟨ν,⟨hn,.inr ⟨ht,small_pulse hc x⟩⟩,hd⟩
  have hp := hc.1.normal_period (hT.2.2.1.shift x)
  exact ⟨1/100,⟨by norm_num,.inl (by norm_num)⟩,GrowingSym.tame hc.1 hw ha
    (translation hc.1 hw hv hr) hn hd hz hp
    (mul_pos hT.2.1 (sqrt_pos.mpr hc.1.v₀_pos)) (by norm_num)⟩

theorem physical (hc : c.Planar) (hw : PositiveCell c.upper W) (hv : Varies W)
    (hr : Direction c W R) (ha : Allows c W R ν) (hn : 0 ≤ ν) (ht : ν < 3/2)
    {u : Jet} (h : Reduced (potential c W) R 1 u) (r : Realizes (potential c W) R 1 u D)
    (hg : GrowingODE.Controlled u.1 (fun z => ν*|z|)) (hd : D ≠ 0) (t : ℝ) :
    Avoids (oriented R D t) (sectionData D t) := by
  have a := translation hc.1 hw hv hr
  have hh := GrowingPoint.difference hc.1 hw h r hg
  obtain ⟨z,hz⟩ := GrowingSym.crest_exists hc hw hv hr
  obtain ⟨δ,hδ,hf⟩ := admissible_rate hc hw hv hr ha hn ht hh hz
  have k := mode hc.1 hw a hδ
  have f : Solution c (c.normalized W) δ D :=
    ⟨k.base,hδ,hf,(GrowingSym.axial hc.1 hw ha a hn hh hz).even⟩
  exact homotopy a k f h r hd hz
    (rigidity hc.1 hw ha (right_mem_Icc.mpr zero_le_one) h r a hg) t

end Tangential.GrowingAngle

