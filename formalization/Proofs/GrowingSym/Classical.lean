module
public import Proofs.GrowingSym.Window

/-! Compact tests recover the reduced weak equation from a classical solution at the physical endpoint. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data

variable {c : Cells} {D R W V U : Field} {ν : ℝ}

lemma test_zero (hd : ContDiff ℝ ∞ D) (he : lap D = potential c W * D)
    (h : localForm (jet D)) (hV : Moderate (potential c W))
    {f : Field} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    MovingTest.pair D (op (potential c W) f) = 0 := by
  have hg := good_of_rapid (compact_rapid hf hs)
  have hk := of_compact hs
  have ht : testOn univ f := ⟨hf,hs,subset_univ _⟩
  have hx := ((jet_weak ((dx_smooth hd).of_le (by simp))).2.2.2 f ht).1
  have hy := ((jet_weak ((dy_smooth hd).of_le (by simp))).2.2.2 f ht).2
  simp only [jet,Measure.restrict_univ] at hx hy
  have hi := ((dx_smooth (dx_smooth hd)).continuous.mul hf.continuous).integrable_of_hasCompactSupport (μ:=volume)
    (hs.mul_left)
  have hj := ((dy_smooth (dy_smooth hd)).continuous.mul hf.continuous).integrable_of_hasCompactSupport (μ:=volume)
    (hs.mul_left)
  change MovingTest.pair (jet D).1 _ = _
  rw [← pairing_eq h hV hg hk]
  simp only [pairing,jet,show ∀ x, potential c W x * D x * f x =
    dx (dx D) x * f x + dy (dy D) x * f x by
      intro x
      rw [← Pi.mul_apply,← he,lap,Pi.add_apply,add_mul]]
  have ia := (hg.x.test hk.x).int (fst h)
  have ib := (hg.y.test hk.y).int (snd h)
  erw [integral_add (ia.add ib) (hi.add hj),integral_add ia ib,integral_add hi hj]
  simp only [jet,Pi.mul_apply]
  linarith only [hx,hy]

lemma reduced (a : Translation (potential c W) R U) (h : Reg ν 1 D)
    (he : lap D = potential c W * D) :
    Reduced (potential c W) R 1 (jet D) := by
  have hf := form h
  have hr := a.axis
  have ho := hr.operator a.potential
  have hl := loc_mul ((proj_loc (val hf) hr).smul (2:ℝ)) (hr.projected ho).continuous
  refine ⟨a.potential,hr,a.frame.unit,hf,?_,fun f hd hk => ?_⟩
  · exact (hl.sub (proj_loc (val hf) ho)).sub ((speed_loc hf hr.y).smul (2:ℝ))
  simpa [forcing,jet] using test_zero (h.base.1 ()) he hf a.potential hd hk

lemma realizes (h : Reg ν 1 D) (he : lap D = V * D) :
    Realizes V R 1 (jet D) D :=
  ⟨h.base.1 (),EventuallyEq.rfl,EventuallyEq.rfl,EventuallyEq.rfl,by simpa [source,driver] using he⟩

end Tangential.GrowingSym

