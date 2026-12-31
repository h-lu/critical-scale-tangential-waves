module
public import Proofs.Certificate.Pi

/-! Exact normal moments for a cosine times an even power.
The recurrence only involves the square of pi. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real MeasureTheory

def moment (r i : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^(2*r) * cos (i*π*x)

lemma moment_zero (r : ℕ) : moment r 0 = 1/(2*r+1) := by
  simp only [moment,Nat.cast_zero,zero_mul,cos_zero,mul_one,integral_pow,
    one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_mul,Nat.cast_ofNat]

lemma moment_one {i : ℕ} (hi : 0 < i) : moment 0 i = 0 := by
  have hp : 0 < (i:ℝ)*π := by positivity
  have hd (x : ℝ) : HasDerivAt (fun t => sin (i*π*t)) (cos (i*π*x)*(i*π)) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (i*π)).sin
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun x _ => hd x) ((by fun_prop : Continuous (fun t => cos (i*π*t)*(i*π))).intervalIntegrable ..)
  rw [intervalIntegral.integral_mul_const,mul_one,mul_zero,sin_zero,sin_nat_mul_pi,sub_zero] at h
  simpa only [moment,mul_zero,pow_zero,one_mul] using (mul_eq_zero.mp h).resolve_right hp.ne'

lemma moment_step (r i : ℕ) :
    (i:ℝ)^2 * π^2 * moment (r+1) i =
      (2*r+2) * ((-1:ℝ)^i - (2*r+1)*moment r i) := by
  let n := 2*r
  let w := (i:ℝ)*π
  let g (x : ℝ) := w*x^(n+2)*sin (w*x) + ((n:ℝ)+2)*x^(n+1)*cos (w*x)
  let f (x : ℝ) := w^2*(x^(n+2)*cos (w*x)) +
      ((n:ℝ)+2)*((n:ℝ)+1)*(x^n*cos (w*x))
  have hd (x : ℝ) : HasDerivAt g (f x) x := by
    have h1 := (hasDerivAt_id' x).const_mul w
    have h2 := ((hasDerivAt_pow (n+2) x).const_mul w).mul h1.sin
    have h3 := ((hasDerivAt_pow (n+1) x).const_mul ((n:ℝ)+2)).mul h1.cos
    convert h2.add h3 using 1
    simp only [f,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [show n+2-1 = n+1 by omega]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun x _ => hd x) ((by unfold f; fun_prop : Continuous f).intervalIntegrable ..)
  have h1 (v : ℝ) (k : ℕ) : IntervalIntegrable (fun x => v*(x^k*cos (w*x))) volume 0 1 :=
    (show Continuous (fun x => v*(x^k*cos (w*x))) by fun_prop).intervalIntegrable ..
  unfold f at he
  rw [intervalIntegral.integral_add (h1 ..) (h1 ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  simp only [g,n,w,mul_zero,mul_one,one_pow,zero_pow (Nat.succ_ne_zero _),sin_nat_mul_pi,
    cos_nat_mul_pi,zero_mul,add_zero,zero_add,sub_zero,Nat.cast_mul,Nat.cast_ofNat,mul_pow] at he
  unfold moment
  rw [show 2*(r+1) = 2*r+2 by omega]
  linarith only [he]

end Tangential.Certificate
