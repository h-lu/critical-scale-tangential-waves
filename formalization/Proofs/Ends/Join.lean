module
public import Proofs.Ends.Piece

@[expose] public noncomputable section
namespace Tangential.Ends
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def eval (v : Jet) (x : Pt) : ℝ × ℝ × ℝ := (v.1 x,v.2.1 x,v.2.2 x)
def bar (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1,p.2.1,-p.2.2)
lemma eval_sum (v u : Jet) (p : Pt) : eval (v+u) p = eval v p + eval u p := rfl
lemma eval_move (v : Jet) (a : ℝ) (p : Pt) : eval (shiftJet v a) p = eval v (move a p) := rfl
lemma eval_per {L : ℝ} {v : Jet} (hp : PeriodJet L v) (p : Pt) :
    eval v (move L p) = eval v p := by
  change (shift v.1 L p,shift v.2.1 L p,shift v.2.2 L p) = _
  unfold PeriodJet Period at hp
  rw [hp.1,hp.2.1,hp.2.2]
  rfl

variable {l : ℝ} {v u : Jet} {p : Pt}
lemma tile_eq (hl : 0 < l) (v : Jet) (a : Line) (hp : p ∈ slab l) :
    eval (tile hl v a) p = eval (piece v a) p ∧
    eval (tile hl v a) (R 0 p) = bar (eval (piece v a) p) := by
  have h : p ∈ belt (-(2*l/2)) (-(2*l/2)+2*l) := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have k : R 0 p ∈ belt (-(2*l/2)) (-(2*l/2)+2*l) :=
    ⟨by simp only [R]; linarith [hp.2],by simp only [R]; linarith [hp.1]⟩
  simp only [tile,Wrap.fold,eval,Wrap.on_belt _ _ p h,Wrap.on_belt _ _ (R 0 p) k,even,
    side_pos _ _ hp.1,side_neg _ _ hp.1,neg_one_mul,one_mul,bar,and_self]

def left (l : ℝ) : Line := fun y => 1-ramp l y
def right (l : ℝ) : Line := fun y => ramp l (l-y)
lemma left_trim (hl : 0 < l) : Trim l (left l) :=
  ⟨hl,contDiff_const.sub (ramp_reg _),fun _ hy => sub_eq_zero.mpr (ramp_right hl hy.le).symm⟩
lemma right_trim (hl : 0 < l) : Trim l (right l) :=
  ⟨hl,(ramp_reg _).comp (contDiff_const.sub contDiff_id),fun y hy => ramp_left hl (by linarith)⟩

lemma left_der (l y : ℝ) : deriv (left l) y = -deriv (ramp l) y := deriv_const_sub 1

lemma right_der (l y : ℝ) : deriv (right l) y = -deriv (ramp l) (l-y) := by
  have he := (((ramp_reg l).differentiable (by simp) (l-y)).hasDerivAt.comp y
    ((hasDerivAt_id' _).const_sub l)).deriv
  rw [mul_neg_one] at he
  exact he

def join (hl : 0 < l) (v : Jet) : Jet :=
  tile hl v (left l) + shiftJet (tile hl (back l v) (right l)) (-l)

structure Doubles (l : ℝ) (v u : Jet) : Prop where
  form : CellForm (some (2*l)) u
  pos : ∀ p ∈ slab l, eval u p = eval v p
  neg : ∀ p ∈ slab l, eval u (R 0 p) = bar (eval v p)

lemma doubles (hl : 0 < l) (hv : StripTest (slab l) v) : Doubles l v (join hl v) := by
  have ht := tile_form (right_trim hl) (test_reverse hv)
  refine ⟨(tile_form (left_trim hl) hv).add (ht.rotate _),?_,?_⟩
  · intro p hp
    have hq : R l p ∈ slab l := show p ∈ R l ⁻¹' slab l by rwa [R_slab]
    rw [join,eval_sum,eval_move,show move (-l) p = R 0 (R l p) by ext <;> simp [R,move]; ring,
      (tile_eq hl _ _ hp).1,(tile_eq hl _ _ hq).2]
    simp only [eval,bar,piece,back,Pi.add_apply,Pi.neg_apply,mult_val,Function.comp_apply,
      right_der,left,right,left_der,R,sub_sub_cancel,Prod.mk_add_mk]
    congr 1 <;> first | ring1 | (congr 1 <;> ring)
  intro p hp
  have hq : R l p ∈ slab l := show p ∈ R l ⁻¹' slab l by rwa [R_slab]
  rw [join,eval_sum,eval_move,← eval_per ht.2.2.2 (move (-l) (R 0 p)),
    show move (2*l) (move (-l) (R 0 p)) = R l p by ext <;> simp [R,move]; ring,
    (tile_eq hl _ _ hp).2,(tile_eq hl _ _ hq).1]
  simp only [eval,bar,piece,back,Pi.add_apply,Pi.neg_apply,mult_val,Function.comp_apply,
    right_der,left,right,left_der,R,sub_sub_cancel,Prod.mk_add_mk]
  congr 1 <;> first | ring1 | (congr 1 <;> ring)

end Tangential.Ends
