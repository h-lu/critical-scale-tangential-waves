module
public import Proofs.Radial.Iterate

/-! Normal bounds for repeated Γ derivatives. Near zero we apply the
mean value theorem to a weighted derivative, keeping all bounds uniform
in the second variable. -/
@[expose] public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {f g : Field} {r t : ℝ} {n : ℕ}

def Control (r : ℝ) (f : Field) :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s → ∀ z, |f (s,z)| ≤ C * Real.exp (r*s)

def Controls (r : ℝ) (n : ℕ) (f : Field) := ∀ i ≤ n, Control r (dx^[i] f)

lemma Control.of_bound (h : Rates.Bound r (fun _ : Unit => f)) : Control r f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun s hs z => by simpa only [abs_of_nonneg hs] using h () (s,z)⟩

lemma Control.mono (h : Control r f) (ht : r ≤ t) : Control t f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun s hs z => (h s hs z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hs)) hC.le)⟩

lemma Control.add (h : Control r f) (k : Control r g) : Control r (f+g) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨C+D,by positivity,fun s hs z => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h s hs z) (k s hs z))

lemma Control.smul (h : Control r f) (a : ℝ) : Control r (a • f) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(|a|+1)*C,by positivity,fun s hs z => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (lt_add_one _).le (h s hs z) (abs_nonneg _) (by positivity)

lemma Control.neg (h : Control r f) : Control r (-f) := by simpa using h.smul (-1)

lemma dx_iter_smooth (h : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (dx^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact dx_smooth ih

lemma coordinate_der (h : Axial f) (n : ℕ) (x : Pt) :
    x.1 * dx^[n+1] (radial f) x + (n+1:ℝ) * dx^[n] (radial f) x = -dx^[n+2] f x := by
  induction n generalizing x with
  | zero =>
    have hh := congrArg dx (coord_radial h)
    rw [dx_mul differentiable_fst h.next.diff,show dx Prod.fst = fun _ => 1 by ext; simp [dx],
      show dx (-dx f) = -dx (dx f) from funext fun _ => deriv.neg] at hh
    simpa [add_comm] using congrFun hh x
  | succ n ih =>
    have hd (g : Field) (hg : ContDiff ℝ ∞ g) (n : ℕ) :=
      (dx_iter_smooth hg n).differentiable (by simp)
    have hd' (g : Field) (hg : ContDiff ℝ ∞ g) (n : ℕ) :=
      slice_x (hd g hg n) x
    have he := (((hasDerivAt_id' x.1).mul (hd' _ h.next.smooth (n+1))).add
      ((hd' _ h.next.smooth n).const_mul (n+1:ℝ)))
    have hh : (fun y => y * dx^[n+1] (radial f) (y,x.2) +
        (n+1:ℝ)*dx^[n] (radial f) (y,x.2)) = (fun y => -dx^[n+2] f (y,x.2)) :=
      funext fun y => ih (y,x.2)
    have he' := (hd' _ h.smooth (n+2)).neg
    have hk := he.unique (hh.symm ▸ show HasDerivAt (fun y => -dx^[n+2] f (y,x.2))
      _ x.1 from he')
    simp only [Function.iterate_succ_apply',Nat.cast_succ] at hk ⊢
    linarith only [hk]

lemma coord_low (h : Axial f) (n : ℕ) (s z : ℝ) (hs : 0 < s) :
    ∃ u ∈ Ioo 0 s, |dx^[n] (radial f) (s,z)| ≤ |dx^[n+2] f (u,z)| := by
  let F := dx^[n] (radial f)
  have hd : Differentiable ℝ F := (dx_iter_smooth h.next.smooth n).differentiable (by simp)
  have he (u : ℝ) : HasDerivAt (fun t => t^(n+1)*F (t,z)) (u^n * (-dx^[n+2] f (u,z))) u := by
    convert ((hasDerivAt_id' u).fun_pow (n+1)).mul (slice_x hd (u,z)) using 1
    · rw [← coordinate_der h n (u,z),show dx^[n+1] (radial f) = dx F from
        Function.iterate_succ_apply' ..]
      simp only [Nat.add_sub_cancel,Nat.cast_succ,F]
      ring
  obtain ⟨u,hu,hh⟩ := mv_step (fun u _ => he u) hs
  rw [zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,sub_zero] at hh
  have ha := congrArg abs hh
  simp only [abs_mul,abs_neg,abs_pow,abs_of_pos hs,abs_of_pos hu.1] at ha
  refine ⟨u,hu,le_of_mul_le_mul_left ?_ (pow_pos hs (n+1))⟩
  change s^(n+1)*|F (s,z)| ≤ _
  rw [ha,pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2.le _) (abs_nonneg _)) hs.le

end Tangential.Radial

