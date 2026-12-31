module
public import Proofs.Certificate.Potential

/-! Pointwise control on the unit interval. Integrating two
different weights on the two sides of the observation point cancels
the flux there. The sign information at the outer boundary suffices. -/
public noncomputable section
namespace Tangential.Certificate.Upper
open Real Set MeasureTheory

private lemma alg {t z y w r δ u : ℝ} (ht : |t| ≤ 1) (hu : 4/5 ≤ u)
    (hδ : |δ| ≤ 1/10^16) (hw : w = 81*(u*z - r - δ)) :
    z^2+t*(2*z*y)-(y*y+z*w)/3 ≤ 27*(r^2+1/10^32) := by
  have ht' := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hd' := sq_le_sq.mpr (hδ.trans (le_abs_self _))
  rw [hw]
  nlinarith only [hd',mul_le_mul_of_nonneg_right ht' (sq_nonneg z),
    mul_le_mul_of_nonneg_right hu (sq_nonneg z),sq_nonneg (3*t*z-y),
    sq_nonneg (2*r-z),sq_nonneg (2*δ-z),sq_nonneg z]

private def W (x : ℝ) := 27*(R x^2+1/10^32)
private lemma W_cont : Continuous W := by
  have := cont_R
  unfold W
  fun_prop

private lemma W_int : (∫ x in (0:ℝ)..1, W x) ≤ (3/10^8:ℝ)^2 := by
  unfold W
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (f:=fun x => R x^2) (g:=fun _ => 1/10^32)
    ((cont_R.pow 2).intervalIntegrable ..) (intervalIntegrable_const),
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [R_sq]

private def flux (e d : Line) (a x : ℝ) := (x-a)*e x^2 - e x*d x/3

private lemma flux_bound {e d w u δ : Line} (he : ∀ x, HasDerivAt e (d x) x)
    (hd : ∀ x, HasDerivAt d (w x) x) (hu : ∀ x, 4/5 ≤ u x)
    (hδ : ∀ x, |δ x| ≤ 1/10^16)
    (hw : ∀ x, w x = 81*(u x*e x - R x - δ x)) {a s t : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    flux e d a t - flux e d a s ≤ ∫ x in s..t, W x := by
  let g := fun x => e x^2+(x-a)*(2*e x*d x)-(d x*d x+e x*w x)/3
  have h (x : ℝ) : HasDerivAt (flux e d a) (g x) x := by
    unfold flux
    simpa [g,Pi.sub_def,Pi.mul_def] using
      ((((hasDerivAt_id' x).sub_const a).mul ((he x).pow 2)).sub
        (((he x).mul (hd x)).div_const 3))
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt) W_cont.integrableOn_Icc (fun x hx => ?_)
  exact alg (abs_le.mpr (by constructor <;> linarith [ha.1,ha.2,hx.1,hx.2])) (hu x) (hδ x) (hw x)

theorem uniform {e d w u δ : Line} (he : ∀ x, HasDerivAt e (d x) x)
    (hd : ∀ x, HasDerivAt d (w x) x) (hu : ∀ x, 4/5 ≤ u x)
    (hδ : ∀ x, |δ x| ≤ 1/10^16)
    (hw : ∀ x, w x = 81*(u x*e x - R x - δ x))
    (h₀ : d 0 = 0) (h₁ : e 1 * d 1 ≤ 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |e x| ≤ 3/10^8 := by
  have h := add_le_add
    (flux_bound he hd hu hδ hw (left_mem_Icc.mpr zero_le_one) le_rfl hx.1 hx.2)
    (flux_bound he hd hu hδ hw (right_mem_Icc.mpr zero_le_one) hx.1 hx.2 le_rfl)
  rw [intervalIntegral.integral_add_adjacent_intervals (W_cont.intervalIntegrable ..)
    (W_cont.intervalIntegrable ..)] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  unfold flux at h
  rw [h₀] at h
  linarith only [h,W_int,h₁]

end Tangential.Certificate.Upper
