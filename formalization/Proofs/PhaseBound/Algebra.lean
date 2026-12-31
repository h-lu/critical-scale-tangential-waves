module
public import Proofs.PhaseBound.Base

/-! Directional differentiation of sums and products under eventual local bounds. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D H : Domain E} {f g u : ℝ → E → ℝ} {p : E}
  {a b t r : ℝ} {m n k : ℕ} {P Q R : (ℝ → E → ℝ) → Prop}

variable [Closed D P]

lemma Tier.zero (n : ℕ) : Tier D P n 0 := by
  induction n with
  | zero => exact ⟨Eventually.of_forall fun _ _ _ => contDiffAt_const,Closed.zero D⟩
  | succ n ih =>
    refine ⟨ih,fun v => ih.congr ?_⟩
    exact Eventually.of_forall fun t x _ => Eventually.of_forall fun y => by
      simp [PhaseBound.diff]

lemma Tier.add (h : Tier D P n f) (k : Tier D P n g) : Tier D P n (f+g) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,Closed.plus (D:=D) h.base.2 k.base.2⟩
    filter_upwards [h.base.1,k.base.1] with t hf hg x hx
    exact (hf x hx).add (hg x hx)
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun v => (ih (h.2 v) (k.2 v)).congr ?_⟩
    filter_upwards [h.base.1.differentiable,k.base.1.differentiable] with t hf hg x hx
    filter_upwards [hf x hx,hg x hx] with y hy hz
    simp only [diff,Pi.add_apply,fderiv_add hy hz,add_apply]

lemma Tier.sub (h : Tier D P n f) (k : Tier D P n g) : Tier D P n (f-g) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,Closed.minus (D:=D) h.base.2 k.base.2⟩
    filter_upwards [h.base.1,k.base.1] with t hf hg x hx
    exact (hf x hx).sub (hg x hx)
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun v => (ih (h.2 v) (k.2 v)).congr ?_⟩
    filter_upwards [h.base.1.differentiable,k.base.1.differentiable] with t hf hg x hx
    filter_upwards [hf x hx,hg x hx] with y hy hz
    simp only [diff,Pi.sub_apply,fderiv_sub hy hz,sub_apply]

omit [Closed D P] in
lemma Tier.product [Closed D R] (h : Tier D P n f) (k : Tier D Q n g)
    (hp : ∀ {f g}, P f → Q g → R (f*g)) : Tier D R n (f*g) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨?_,hp h.base.2 k.base.2⟩
    filter_upwards [h.base.1,k.base.1] with t hf hg x hx
    exact (hf x hx).mul (hg x hx)
  | succ n ih =>
    refine ⟨ih h.1 k.1,fun v => ((ih h.1 (k.2 v)).add (ih (h.2 v) k.1)).congr ?_⟩
    filter_upwards [h.base.1.differentiable,k.base.1.differentiable] with t hf hg x hx
    filter_upwards [hf x hx,hg x hx] with y hy hz
    simp only [diff,Pi.mul_apply,Pi.add_apply,fderiv_mul hy hz,add_apply,smul_apply,smul_eq_mul]
    ring

lemma Jets.zero : Jets D P 0 := Tier.zero
lemma Jets.add (h : Jets D P f) (k : Jets D P g) : Jets D P (f+g) :=
  fun n => (h n).add (k n)
lemma Jets.sub (h : Jets D P f) (k : Jets D P g) : Jets D P (f-g) :=
  fun n => (h n).sub (k n)
omit [Closed D P] in
lemma Jets.product [Closed D R] (h : Jets D P f) (k : Jets D Q g)
    (hp : ∀ {f g}, P f → Q g → R (f*g)) : Jets D R (f*g) :=
  fun n => (h n).product (k n) hp

lemma Jets.sum {ι : Type*} {F : ι → ℝ → E → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Jets D P (F i)) : Jets D P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Jets.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Tangential.PhaseBound
