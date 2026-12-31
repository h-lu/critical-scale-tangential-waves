module
public import Proofs.Normal.Side

public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {O : Set Pt} {n : ℕ} {f g : Field} {a : SupField}

lemma Grade.add (h : Grade O n f) (k : Grade O n g) : Grade O n (f+g) :=
  ⟨h.1.add k.1,fun p hp => (h.2 p hp).add (k.2 p hp)⟩
lemma Grade.mul (h : Grade O n f) (k : Grade O n g) : Grade O n (f*g) :=
  ⟨h.1.mul k.1,fun p hp => (h.2 p hp).mul (k.2 p hp)⟩

lemma Horizontal.add (h : Horizontal O n f) (k : Horizontal O n g) (hO : IsOpen O) :
    Horizontal O n (f+g) := by
  intro i
  have he : EqOn (dx^[i] (f+g)) (dx^[i] f + dx^[i] g) (rim O) := by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply']
      intro p hp
      refine ((xevent hO ih hp).deriv_eq).trans ?_
      exact ((h i).2.deriv hp |>.add ((k i).2.deriv hp)).deriv
  exact ((h i).add (k i)).congr hO he

lemma dx_sum (hO : IsOpen O) {i : ℕ}
    (h : ∀ l ≤ i, LineX O (dx^[l] f)) (k : ∀ l ≤ i, LineX O (dx^[l] g)) (m : ℕ) (hm : m ≤ i) :
    EqOn (dx^[m] (f+g)) (dx^[m] f + dx^[m] g) (rim O) := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    have ht := Nat.le_of_succ_le hm
    simp only [Function.iterate_succ_apply']
    intro p hp
    exact ((xevent hO (ih ht) hp).deriv_eq).trans
      (((h m ht).deriv hp).add ((k m ht).deriv hp)).deriv

lemma Horizontal.mul (h : Horizontal O n f) (k : Horizontal O n g) (hO : IsOpen O) :
    Horizontal O n (f*g) := by
  suffices ∀ i : ℕ, ∀ m ≤ i, Grade O n (dx^[m] (f*g)) from fun i => this i i le_rfl
  intro i
  induction i generalizing f g with
  | zero =>
    rintro m hm
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact h.base.mul k.base
  | succ i ih =>
    intro m hm
    rcases m with _|m
    · exact h.base.mul k.base
    have hmi := Nat.le_of_succ_le_succ hm
    have he : EqOn (dx (f*g)) (dx f * g + f * dx g) (rim O) := fun p hp =>
      ((h.base.2.deriv hp).mul (k.base.2.deriv hp)).deriv
    have hb : ∀ m ≤ i, Grade O n (dx^[m] (dx f*g+f*dx g)) := by
      intro m hm
      exact ((ih h.next k m hm).add (ih h k.next m hm)).congr hO
        (dx_sum hO (fun l hl => (ih h.next k l hl).2)
          (fun l hl => (ih h k.next l hl).2) m hm)
    exact (hb m hmi).congr hO (iterate_eq hO he m)

lemma Horizontal.sub (h : Horizontal O n f) (k : Horizontal O n g) (hO : IsOpen O) :
    Horizontal O n (f-g) := by
  have hc : Horizontal O n (-1 : Field) :=
    horiz_of_smooth hO (contDiffOn_const (c:=(-1:ℝ)))
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (hc.mul k hO) hO

lemma move_diff (ha : ContDiff ℝ ∞ (move a)) :
    ∃ b : SupField, ContDiff ℝ ∞ (move b) ∧ dx a = (b : Field) ∧ LineX O a := by
  let b := deriv (move a) 0
  have hd (p : Pt) (t : ℝ) := ((BoundedContinuousFunction.evalCLM ℝ p).hasFDerivAt.comp_hasDerivAt
    t (ha.differentiable (by simp) t).hasDerivAt)
  have hs (p : Pt) (t : ℝ) :
      HasDerivAt (fun s => a (s,p.2)) (deriv (move a) t p) (p.1+t) := by
    have hh := HasDerivAt.comp_sub_const (p.1+t) p.1 (hd p _)
    change HasDerivAt (fun s => a (p.1+(s-p.1),p.2)) (deriv (move a) (p.1+t-p.1) p) (p.1+t) at hh
    simpa only [add_sub_cancel_left,add_sub_cancel] using! hh
  have he : dx a = (b : Field) := funext fun p => by
    simpa only [dx,b,add_zero] using (hs p 0).deriv
  have hm : move b = deriv (move a) := by
    funext t
    apply BoundedContinuousFunction.ext
    intro p
    rw [move_apply,← show dx a (slide t p) = b (slide t p) from congrFun he _]
    exact (hs p t).deriv
  refine ⟨b,by rw [hm]; exact ha.deriv' ,he,fun p _ => ?_⟩
  simpa only [add_zero] using (hs p 0).differentiableAt

lemma horiz_of_move (ha : ContDiff ℝ ∞ (move a)) : Horizontal O 0 a := by
  intro i
  induction i generalizing a with
  | zero =>
    refine ⟨?_,(move_diff (O:=O) ha).choose_spec.2.2⟩
    simpa using a.continuous.continuousOn (s:=rim O)
  | succ i ih =>
    obtain ⟨b,hb,he,_⟩ := move_diff (O:=O) ha
    rw [Function.iterate_succ_apply,he]
    exact ih hb

end Tangential.Wall.Flat
