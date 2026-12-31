module
public import Proofs.GrowingSym.Even

/-! Crossing one whole period changes a growing solution only by a translation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data
open GrowthWeight

variable {c : Cells} {W R U D w : Field} {ν T : ℝ}

lemma shifted (h : c.DifferenceField w w ν D) (hp : Period w T) (hn : 0 ≤ ν) :
    c.DifferenceField w w ν (shift D T) := by
  obtain ⟨C,hC,hb⟩ := h.2.2
  refine ⟨smooth_shift h.1 T,fun x => ?_,C*exp (ν*|T|),by positivity,fun x => ?_⟩
  · rw [lap_shift h.1]
    have he := h.2.1 (x.1,x.2+T)
    change -shift (lap D) T x + (c.V x.1 - shift w T x - shift w T x)*shift D T x = 0 at he
    rwa [hp] at he
  exact (hb (x.1,x.2+T)).trans (by
    rw [mul_assoc,← exp_add,← mul_add,add_comm |T|]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn)) hC.le)

lemma change_zero (a : Translation (potential c W) R U) (h : Reg ν 1 D)
    (he : lap D = potential c W * D) (hp : Period U T)
    {z : ℝ} (hz : proj R U z = 0) : proj (dy U) (shift D T-D) z = 0 := by
  have hr := reduced a h he
  have k : Realizes (potential c W) R 1 (jet D) D := realizes h he
  have hs (s) : U (s,z+T) = 0 := by
    change shift U T (s,z) = 0
    rw [hp,a.aligned (s,z),hz,zero_mul]
  have hz' : proj R U (z+T) = 0 := by simp [proj,hs]
  have hj := constant hr k a (z+T) z
  rw [at_crest a hz' hr k,at_crest a hz hr k,neg_inj] at hj
  have hm (s) : dy U (s,z+T) = dy U (s,z) := congrFun
    (hp.dy (a.rapid.smooth.differentiable (by simp))) (s,z)
  have hi := ((k.sections hr).2 (z+T)).integrable_mul ((good_of_rapid a.rapid.y).slice z)
  have hl := ((k.sections hr).2 z).integrable_mul ((good_of_rapid a.rapid.y).slice z)
  simp only [proj,hm] at hj
  simp only [proj,shift,Pi.sub_apply,sub_mul]
  erw [integral_sub hi hl]
  exact sub_eq_zero.mpr hj

theorem jump (hc : c.Lines) (hw : PositiveCell c.upper W) (ha : Allows c W R ν)
    (a : Translation (potential c W) R (dy (c.normalized W))) (hn : 0 ≤ ν)
    (hd : c.DifferenceField (c.normalized W) (c.normalized W) ν D)
    {z : ℝ} (hz : proj R (dy (c.normalized W)) z = 0) (hp : Period (c.normalized W) T) :
    ∃ b : ℝ, shift D T-D = b • dy (c.normalized W) := by
  have hh := hd.higher hc (hc.normalized hw) (hc.normalized hw) hn 1
  have hl : lap D = potential c W * D := by rw [GrowingPoint.potential_eq,hd.eq]
  have hq := hp.dy (((hc.normalized hw).higher hc 0).1 () |>.differentiable (by simp))
  exact stationary hc hw ha a hn ((shifted hd hp hn).sub hd) hz (change_zero a hh hl hq hz)

end Tangential.GrowingSym

