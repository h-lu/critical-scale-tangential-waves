module
public import Proofs.Trace.Source

/-! Regularity and uniform pointwise inequalities for the two signs of
the comparison field. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff

lemma Ground.Regular.neg {t : Option ℝ} {u : Field} (h : Regular t u) :
    Regular t (-u) := by
  have hx (f : Field) : dx (-f) = -dx f := funext fun _ => deriv.neg
  have hy (f : Field) : dy (-f) = -dy f := funext fun _ => deriv.neg
  refine ⟨h.reg.neg,?_,hx u ▸ ?_,hy u ▸ ?_,?_,?_⟩
  · cases t with
    | none => trivial
    | some T => exact ⟨h.per.1,congrArg Neg.neg h.per.2⟩
  · exact h.x.neg
  · exact h.y.neg
  · rw [hx,hx]; exact h.xx.neg
  · rw [hy,hy]; exact h.yy.neg

namespace Trace
variable {V : Line} {W : Field} {t : Option ℝ} {B C d a : ℝ}
variable (hw : PositiveCell V W) (hV : IsUpper V)
include hw hV

lemma regular (ha : Allowed t W) (d : ℝ) : Ground.Regular t (comparison d W) := by
  have h := hw.higher hV 3
  have hl := reg_linear d
  have h1 := hl.differentiable (by simp)
  have h2 := (dx_smooth (hw.smooth hV)).differentiable (by simp)
  have h3 := c2 (dx_smooth (hw.smooth hV))
  have hy : dy (comparison d W) = 0 - dy (dx W) := by
    rw [comparison,dy_sub h1 h2,dy_linear]
  have hx : dx (comparison d W) = (fun _ => d) - dx (dx W) := by
    rw [comparison,dx_sub h1 h2,dx_linear]
  refine ⟨c2 (hl.sub (dx_smooth (hw.smooth hV))),ha.dx.sub_line _,?_,?_,?_,?_⟩
  · rw [hx]
    exact (bounded_const d).sub (NormalDecay.of_higher (n := 1) h.2.1.2.1).bounded
  · rw [hy]
    exact (bounded_const 0).sub (NormalDecay.of_higher (n := 1) h.2.1.2.2).bounded
  · rw [hx,dx_sub (differentiable_const _) (diff_dx h3)]
    have h0 : dx (fun _ => d) = 0 := by ext; simp [dx]
    rw [h0]
    exact (bounded_const 0).sub (NormalDecay.of_higher (n := 0) h.2.1.2.1.2.1).bounded
  · rw [hy,dy_sub (show Differentiable ℝ (0 : Field) from differentiable_const _) (diff_dy h3),
      dy_zero]
    exact (bounded_const 0).sub (NormalDecay.of_higher (n := 0) h.2.1.2.2.2.2).bounded

lemma pos (hd : 0 < d) {x : Pt} (hx : 0 < x.1) : 0 < comparison d W x :=
  sub_pos.mpr (((hw.normal hV).2.2 x.1 x.2 hx).trans (mul_pos hd hx))

lemma positive_iff (hd : 0 < d) (x : Pt) : 0 < comparison d W x ↔ 0 < x.1 := by
  refine ⟨fun h => ?_,pos hw hV hd⟩
  rcases lt_trichotomy x.1 0 with hx|hx|hx
  · have hh := pos hw hV hd (x := (-x.1,x.2)) (neg_pos.mpr hx)
    rw [odd hw hV] at hh
    exact False.elim ((neg_pos.mp hh).not_ge h.le)
  · obtain ⟨s,z⟩ := x
    change s = 0 at hx
    subst s
    simp [comparison,linear,liftLine,hw.dx_zero hV] at h
  · exact hx

lemma negative_iff (hd : 0 < d) (x : Pt) : 0 < (-comparison d W) x ↔ x.1 < 0 := by
  rw [Pi.neg_apply,← show comparison d W (-x.1,x.2) = -comparison d W x from odd hw hV _ _ _,
    positive_iff hw hV hd]
  exact neg_pos

lemma upper (hC : ∀ x, |dx (dx W) x| ≤ C) {x : Pt} (hx : 0 < x.1) :
    comparison d W x ≤ (d+C)*x.1 := by
  obtain ⟨s,z⟩ := x
  obtain ⟨t,ht,he⟩ := mv_step (u := fun r => dx W (r,z))
    (v := fun r => dx (dx W) (r,z)) (a := 0) (b := s)
    (fun r _ => slice_x (diff_dx hw.1.1) (r,z)) hx
  rw [hw.dx_zero hV,sub_zero,sub_zero] at he
  change d*s - dx W (s,z) ≤ (d+C)*s
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp (hC (t,z))).1 (show 0 ≤ s from hx.le)]

lemma lower (hd : 0 < d) (hB : ∀ x, W x ≤ B)
    (hs : ∀ s ∈ Icc 0 (B+V 0), d*s ≤ deriv V s)
    {x : Pt} (hx : 0 < x.1) :
    2*V 0*d*x.1 ≤ -lap (comparison d W) x + 2*(liftLine V-W) x * comparison d W x := by
  rw [source hw hV]
  rcases le_total x.1 (B+V 0) with h|h
  · linarith only [mul_le_mul_of_nonneg_right (hs _ ⟨hx.le,h⟩) (hw.2.2 x).le,
      mul_le_mul_of_nonneg_right (hV.minimum x.1) (mul_pos hd hx).le]
  have hh : V 0 ≤ V x.1-W x := by linarith [hB x,hV.above x.1,le_abs_self x.1]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_pos hd hx).le,
    mul_pos (hV.increasing _ hx) (hw.2.2 x)]

lemma flip (d : ℝ) (x : Pt) :
    -lap (-comparison d W) x + 2*(liftLine V-W) x * (-comparison d W) x =
    -lap (comparison d W) (-x.1,x.2) + 2*(liftLine V-W) (-x.1,x.2) *
      comparison d W (-x.1,x.2) := by
  rw [lap_neg,Pi.neg_apply,Pi.neg_apply,show - -lap (comparison d W) x +
    2*(liftLine V-W) x * -comparison d W x =
    -(-lap (comparison d W) x+2*(liftLine V-W) x * comparison d W x) by ring,
    source hw hV,source hw hV]
  simp only [hV.even,hV.odd,(hw.normal hV).2.1]
  ring

end Trace
end Tangential

