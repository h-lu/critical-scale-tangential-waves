module
public import Proofs.GrowingSym.Period

/-! A periodic solution plus a linearly varying multiple of the translation grows at arbitrarily small exponential rate. -/
@[expose] public noncomputable section
namespace Tangential.GrowingSym
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth GrowingFlux GrowingODE Data
open GrowthWeight

variable {c : Cells} {W R U D w : Field} {ν T b δ : ℝ}

lemma bound (hd : c.DifferenceField w w ν D) (hn : 0 ≤ ν) (hr : SmoothRapid U)
    (hp : Period U T) (ht : 0 < T) (hj : shift D T-D = b • U) (hδ : 0 < δ) :
    c.DifferenceField w w δ D := by
  obtain ⟨A,hA,ha⟩ := hd.2.2
  obtain ⟨B,hB,hb⟩ := GrowingPoint.uniform hr
  let a := b/T
  let g : Field := fun x => D x - a*x.2*U x
  have hg : Period g T := by
    ext x
    have hh : D (x.1,x.2+T)-D x = b*U x := congrFun hj x
    have he : U (x.1,x.2+T) = U x := congrFun hp x
    simp only [shift,g,he,add_mul,mul_add,show a*T = b by exact div_mul_cancel₀ _ ht.ne']
    linarith only [hh]
  let C := A*exp (ν*T)+|a| * T*B
  have hC : 0 < C := by unfold C; positivity
  have hm (x : Pt) : |g x| ≤ C := by
    obtain ⟨y,hy,he⟩ := (hg.fiber x.1).exists_mem_Ico ht x.2 0
    rw [zero_add] at hy
    rw [he]
    change |D (x.1,y) - a*y*U (x.1,y)| ≤ _
    refine (abs_sub _ _).trans (add_le_add ((ha (x.1,y)).trans ?_) ?_)
    · rw [abs_of_nonneg hy.1]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hy.2.le hn)) hA.le
    rw [abs_mul,abs_mul,abs_of_nonneg hy.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _))
      (hb _) (abs_nonneg _) (by positivity)
  refine ⟨hd.1,hd.2.1,C+|a| * B/δ,by positivity,fun x => ?_⟩
  have ht' : |x.2| ≤ exp (δ*|x.2|)/δ := (le_div_iff₀ hδ).mpr (by
    rw [mul_comm]; exact (lt_add_one _).le.trans (add_one_le_exp _))
  rw [show D x = g x + a*x.2*U x by simp [g],add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hm x).trans
    (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by positivity)))) ?_)
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ht' (abs_nonneg _))
    (hb _) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem tame (hc : c.Lines) (hw : PositiveCell c.upper W) (ha : Allows c W R ν)
    (a : Translation (potential c W) R (dy (c.normalized W))) (hn : 0 ≤ ν)
    (hd : c.DifferenceField (c.normalized W) (c.normalized W) ν D)
    {z : ℝ} (hz : proj R (dy (c.normalized W)) z = 0) (hp : Period (c.normalized W) T)
    (ht : 0 < T) (hδ : 0 < δ) : c.DifferenceField (c.normalized W) (c.normalized W) δ D := by
  obtain ⟨b,hb⟩ := jump hc hw ha a hn hd hz hp
  have hq := hp.dy (((hc.normalized hw).higher hc 0).1 () |>.differentiable (by simp))
  exact bound hd hn a.rapid hq ht hb hδ

end Tangential.GrowingSym

