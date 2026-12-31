module
public import Proofs.Radial.Lift

/-! Exponential growth is allowed for the normal potential. A faster
exponential with a constant correction is a supersolution on the half-plane. -/
public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {V : Line} {f : Field} {r : ℝ}

lemma faster (hV : IsUpper V) (k : ℝ) :
    ∃ p : Field, ContDiff ℝ 2 p ∧ ∀ x : Pt, 0 ≤ x.1 →
      Real.exp (k*x.1) ≤ p x ∧ lap p x ≤ 2*V x.1*p x := by
  let C := k^2*Real.exp (|k| * k^2)/(2*V 0)
  have h0 := hV.pos 0
  have hc : 0 ≤ C := by unfold C; positivity
  let q := liftLine (expLine 1 0 k)
  have hq : ContDiff ℝ 2 q := contDiff_line (by unfold expLine; fun_prop)
  let c : Field := fun _ => C
  have he (x) : q x = Real.exp (k*x.1) := by simp [q,liftLine,expLine]
  refine ⟨q+c,hq.add contDiff_const,fun x hx => ?_⟩
  rw [Pi.add_apply,lap_add hq.contDiffAt (show ContDiff ℝ 2 c from contDiff_const).contDiffAt,
    show lap c x = 0 by simp [c,lap,dx,dy],add_zero,
    show lap q x = k^2*q x from expLine_lap _ _ _ _,he]
  refine ⟨le_add_of_nonneg_right hc,?_⟩
  change k^2 * _ ≤ 2 * V x.1 * (_ + C)
  rcases le_total x.1 (k^2) with h|h
  · have h1 := Real.exp_le_exp.mpr (mul_le_mul (le_abs_self k) h hx (abs_nonneg _))
    have h2 : 2*V 0*C = k^2*Real.exp (|k| * k^2) := mul_div_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg k),h2,
      mul_le_mul_of_nonneg_right (hV.minimum x.1) hc,mul_pos (hV.pos x.1) (Real.exp_pos (k*x.1))]
  have hh : k^2 ≤ 2*V x.1 := by linarith [le_abs_self x.1,hV.above x.1,hV.pos x.1]
  exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc) (by linarith [hV.pos x.1]))

lemma absorb (hf : Control r f) {p : Field}
    (hp : ∀ x : Pt, 0 ≤ x.1 → Real.exp ((|r|+1)*x.1) ≤ p x)
    {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x ∈ right 0, (f-a • p) x ≤ C := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨C*Real.exp (|r| * (C/a)),fun x hx => ?_⟩
  have h : 0 ≤ x.1 := hx
  have h1 := hp x h
  have h2 : f x ≤ C * Real.exp (|r| * x.1) := (le_abs_self _).trans
    ((hc _ h _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) h)) hC.le))
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rcases le_total x.1 (C/a) with hh|hh
  · exact (sub_le_self _ (mul_nonneg ha.le ((Real.exp_pos _).le.trans h1))).trans
      (h2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (abs_nonneg _))) hC.le))
  have he : C ≤ Real.exp x.1 * a := (div_le_iff₀ ha).mp
    (hh.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  rw [add_mul,one_mul,Real.exp_add] at h1
  refine le_trans (sub_nonpos.mpr (show f x ≤ a*p x from ?_)) (by positivity)
  exact h2.trans ((mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    (by rw [mul_assoc,mul_left_comm,mul_comm (Real.exp x.1)]; exact mul_le_mul_of_nonneg_left h1 ha.le))

lemma compare_growth (hV : IsUpper V) (hf : ContDiff ℝ 2 f) (hb : Control r f)
    (hz : ∀ x : Pt, x.1 = 0 → f x ≤ 0)
    (he : ∀ x : Pt, 0 < x.1 → 0 < f x → 2*V x.1*f x ≤ lap f x) :
    ∀ x ∈ right 0, f x ≤ 0 := by
  obtain ⟨p,hp,hp'⟩ := faster hV (|r|+1)
  intro y hy
  by_contra! hn
  have hpos (x : Pt) (hx : 0 ≤ x.1) := (Real.exp_pos _).trans_le (hp' x hx).1
  let a := f y / (2*p y)
  have hpy := hpos y hy
  have ha : 0 < a := by unfold a; positivity
  have hc : ContDiff ℝ 2 (a • p) := hp.const_smul a
  have h0 := hV.pos 0
  have hh : ∀ x ∈ right 0, (f-a • p) x ≤ 0 := by
    refine compare_nonpos (closed_right _) (hf.sub hc).continuous.continuousOn
      (fun _ _ => (hf.sub hc).contDiffAt) (absorb hb (fun x hx => (hp' x hx).1) ha) ?_ ?_
    · intro x hx h
      have hx' : x.1 = 0 := le_antisymm (le_of_not_gt fun hh => h (in_right hh)) hx
      exact sub_nonpos.mpr ((hz x hx').trans (mul_pos ha (hpos x hx)).le)
    intro b hb'
    refine ⟨2*V 0*b,by positivity,fun x hx h => ?_⟩
    have hx' : 0 ≤ x.1 := interior_subset hx
    change b ≤ f x - a*p x at h
    have h1 : 0 < f x := by linarith [mul_pos ha (hpos x hx')]
    have h2 := he x (hx'.lt_of_ne (fun e => h1.not_ge (hz _ e.symm))) h1
    have h3 := mul_le_mul_of_nonneg_left (hp' x hx').2 ha.le
    rw [lap_sub hf.contDiffAt hc.contDiffAt,lap_smul,Pi.smul_apply,smul_eq_mul]
    linarith only [h2,h3,mul_le_mul_of_nonneg_right (hV.minimum x.1) hb'.le,
      mul_le_mul_of_nonneg_left h (hV.pos x.1).le]
  have h1 : a*(2*p y) = f y := div_mul_cancel₀ _ (by positivity)
  have h2 : f y - a*p y ≤ 0 := hh y hy
  linarith

end Tangential.Radial

