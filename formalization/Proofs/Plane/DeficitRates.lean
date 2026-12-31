module
public import Proofs.Plane.Higher

/-! All mixed derivatives have arbitrary normal exponential decay with
constants uniform for every bounded family, including all periods. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff

namespace Rates
variable {ι : Type*} {V : Line}

lemma higher_const (ι : Type*) (c : ℝ) (n : ℕ) :
    Higher Growth n (fun (_ : ι) (_ : Pt) => c) := by
  induction n generalizing c with
  | zero =>
    exact ⟨fun _ => contDiff_const,0,le_rfl,|c|+1,by positivity,fun _ _ => by simp⟩
  | succ n ih =>
    refine ⟨ih _,?_,?_⟩
    · unfold dx; simpa using ih 0
    · unfold dy; simpa using ih 0

lemma higher_x (ι : Type*) (n : ℕ) : Higher Growth n (fun (_ : ι) => (Prod.fst : Field)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => contDiff_fst,1,zero_le_one,1,one_pos,fun _ x => ?_⟩
    simp only [one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  | succ n ih =>
    refine ⟨ih,?_,?_⟩
    · unfold dx; simpa using higher_const ι 1 n
    · unfold dy; simpa using higher_const ι 0 n

lemma upper (ι : Type*) (hV : IsUpper V) (n : ℕ) :
    Higher Growth n (fun (_ : ι) => liftLine V) := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := hV.matched.2.2
    refine ⟨fun _ => contDiff_line hV.smooth,1,zero_le_one,|B|+1,by positivity,fun _ x => ?_⟩
    unfold liftLine; rw [one_mul,abs_of_pos (hV.pos _)]
    have he : 1 ≤ Real.exp |x.1| := Real.one_le_exp_iff.mpr (abs_nonneg _)
    nlinarith [Real.add_one_le_exp |x.1|, (abs_le.mp (hB x.1)).2, le_abs_self B,abs_nonneg B]
  | succ n ih =>
    apply Higher.next Growth.gradient ih
    have he : (fun (_ : ι) => lap (liftLine V)) =
        (fun (_ : ι) => liftLine V) * (fun (_ : ι) => liftLine V) -
        (fun (_ : ι) => (Prod.fst : Field)) * (fun (_ : ι) => (Prod.fst : Field)) := by
      funext i x
      simp only [lap_line,Pi.sub_apply,Pi.mul_apply,liftLine]
      nlinarith [hV.matched.2.1 x.1]
    rw [he]
    exact Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul ih ih)
      (Higher.mul Growth.add Growth.mul (higher_x _ _) (higher_x _ _))

theorem deficits (hV : IsUpper V) {B : ℝ} (hB : 0 < B) {F : ι → Field}
    (h : ∀ i, PositiveCell V (F i)) (hb : ∀ i, Uniform univ (F i) B)
    (hc : ∀ i, ContDiff ℝ ∞ (F i)) (n : ℕ) : Higher Rapid n F := by
  induction n with
  | zero =>
    refine ⟨hc,fun b hh => ?_⟩
    obtain ⟨C,hC,hdec⟩ := hV.uniform_decay hB hh
    exact ⟨C,hC,fun i => hdec _ (h i) (hb i)⟩
  | succ n ih =>
    apply Higher.next Rapid.gradient ih
    have he : (fun i => lap (F i)) =
        ((fun (_ : ι) (_ : Pt) => (2:ℝ)) * (fun (_ : ι) => liftLine V) - F) * F := by
      funext i x
      simp only [Pi.mul_apply,Pi.sub_apply,liftLine]
      nlinarith [(h i).1.2 x]
    rw [he]
    exact Higher.mul Rapid.add Growth.mul_rapid
      (Higher.sub Growth.sub (Higher.mul Growth.add Growth.mul (higher_const ι 2 n) (upper ι hV n))
        (Higher.map (fun _ hh => hh.growth) ih)) ih

end Rates

theorem IsUpper.uniform_mixed_of_smooth {V : Line} (hV : IsUpper V)
    (hc : ∀ W, PositiveCell V W → ContDiff ℝ ∞ W)
    (B b : ℝ) (hB : 0 < B) (hb : 0 < b) (i j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell V W → Uniform univ W B →
      ∀ x, |mixed W i j x| ≤ C * Real.exp (-b * |x.1|) := by
  let ι := {W : Field // PositiveCell V W ∧ Uniform univ W B}
  have hh := Rates.deficits hV hB (F := fun W : ι => W.1)
    (fun W => W.2.1) (fun W => W.2.2) (fun W => hc _ W.2.1) (i+j)
  obtain ⟨C,hC,h⟩ := hh.mixed b hb
  exact ⟨C,hC,fun W hW hM => h ⟨W,hW,hM⟩⟩

end Tangential

