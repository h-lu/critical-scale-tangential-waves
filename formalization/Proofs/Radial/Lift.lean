module
public import Proofs.Radial.Barrier

/-! Conjugation by the power s^m turns the radial operator in dimension
2m+1 into the two-coordinate operator plus a nonnegative potential. -/
@[expose] public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {f g U : Field} {r : ℝ} {n : ℕ}

def factor (n : ℕ) : Field := fun x => x.1^n
def lifted (n : ℕ) (f : Field) := factor n * f

lemma factor_reg (n : ℕ) : ContDiff ℝ ∞ (factor n) := contDiff_fst.pow n
lemma lifted_reg (n : ℕ) (h : Axial f) : ContDiff ℝ 2 (lifted n f) :=
  (c2 (factor_reg n)).mul (c2 h.smooth)

lemma factor_dy (n : ℕ) : dy (factor n) = 0 := dy_line _
lemma factor_dx (n : ℕ) (x : Pt) : x.1 * dx (factor n) x = n * factor n x := by
  induction n with
  | zero => simp [dx,factor]
  | succ n ih =>
    have he : factor (n+1) = Prod.fst * factor n := by ext p; rw [Pi.mul_apply]; exact pow_succ' _ _
    rw [he,dx_mul differentiable_fst ((factor_reg n).differentiable (by simp))]
    simp only [Pi.add_apply,Pi.mul_apply,show dx Prod.fst x = 1 by simp [dx],Nat.cast_succ]
    linarith only [congrArg (x.1 * ·) ih]

lemma factor_lap (n : ℕ) (x : Pt) :
    x.1^2 * lap (factor n) x = (n:ℝ)*(n-1:ℝ)*factor n x := by
  have hd := (factor_reg n).differentiable (by simp)
  have he : (Prod.fst : Field)*dx (factor n) = (n:ℝ) • factor n := funext (factor_dx n)
  have h := congrArg dx he
  rw [dx_mul differentiable_fst (diff_dx (c2 (factor_reg n))),dx_smul] at h
  have h' := congrFun h x
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    show dx Prod.fst x = 1 by simp [dx]] at h'
  rw [lap,Pi.add_apply,factor_dy,dy_zero,Pi.zero_apply,add_zero]
  linarith only [congrArg (x.1 * ·) h',congrArg (fun t => ((n:ℝ)-1) * t) (factor_dx n x)]

lemma lap_lift (n : ℕ) (hf : Axial f) (x : Pt) :
    lap (lifted n f) x = lap (factor n) x * f x +
      factor n x * (lap f x - (2*n:ℝ) * radial f x) := by
  rw [lifted,lap_mul (c2 (factor_reg _)) (c2 hf.smooth),factor_dy,Pi.zero_apply]
  linarith only [congrArg (dx (factor n) x * ·) (hf.coord x),
    congrArg (radial f x * ·) (factor_dx n x)]

lemma lap_lift_iter (n : ℕ) (hf : Axial f) (x : Pt) :
    lap (lifted n (radial^[n] f)) x =
      lap (factor n) x * radial^[n] f x + factor n x * radial^[n] (lap f) x := by
  rw [lap_lift n (hf.iter n),hf.iter_lap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

lemma factor_pos (n : ℕ) {x : Pt} (hx : 0 < x.1) : 0 < factor n x := pow_pos hx n

lemma factor_subharmonic (n : ℕ) {x : Pt} (hx : 0 < x.1) : 0 ≤ lap (factor n) x := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hx)
  rw [factor_lap]
  cases n with
  | zero => simp
  | succ n =>
    refine mul_nonneg (mul_nonneg (by positivity) ?_) (factor_pos _ hx).le
    simp

lemma lift_inequality (hf : Axial f) (x : Pt) (hx : 0 < x.1)
    (hp : 0 < lifted n f x) (he : U x * f x ≤ lap f x - (2*n:ℝ)*radial f x) :
    U x * lifted n f x ≤ lap (lifted n f) x := by
  have h := factor_pos n hx
  have hf' := pos_of_mul_pos_right hp h.le
  rw [lap_lift n hf]
  change U x * (factor n x * f x) ≤ _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he h.le).trans
    (le_add_of_nonneg_left (mul_nonneg (factor_subharmonic n hx) hf'.le))

lemma lift_zero (hn : 0 < n) (x : Pt) (hx : x.1 = 0) : lifted n f x = 0 := by
  simp [lifted,factor,hx,zero_pow hn.ne']

lemma Control.lift (hf : Control r f) (n : ℕ) : Control (n+r) (lifted n f) := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨C,hC,fun s hs z => ?_⟩
  have he : s ≤ Real.exp s := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)
  rw [lifted,Pi.mul_apply,factor,abs_mul,abs_pow,abs_of_nonneg hs,add_mul,
    Real.exp_add,Real.exp_nat_mul,mul_left_comm C]
  exact mul_le_mul (pow_le_pow_left₀ hs he n) (hc s hs z) (abs_nonneg _) (by positivity)

lemma bounded_lift (h : ∀ b : ℝ, 0 < b → Control (-b) f) (n : ℕ) :
    ∃ C, ∀ x ∈ right 0, |lifted n f x| ≤ C := by
  obtain ⟨C,_,hc⟩ := ((h (n+1) (by positivity)).lift n).mono (show
    (n:ℝ) + -(n+1) ≤ 0 by linarith)
  exact ⟨C,fun x hx => by simpa using hc x.1 hx x.2⟩

end Tangential.Radial

