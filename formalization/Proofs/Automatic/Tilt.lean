module
public import Proofs.Automatic.Collar

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Barrier
variable {S : Set Pt} {r : ℝ} {x : Pt}

namespace Collar
variable (b : Collar S)

lemma tilt_out (hr : 0 < r) (hx : x ∈ frontier S) :
    0 < fderiv ℝ (b.tilt r) x (grad b.f x) := by
  have he := ((b.curve_der r (b.f x)).comp_hasFDerivAt x
    (b.sign.smooth.differentiable (by simp) x).hasFDerivAt).const_smul (r^2)⁻¹
  have hd := defining_inward (b.defines _ hx)
  rw [map_neg,neg_lt_zero] at hd
  erw [he.fderiv,smul_apply,smul_apply,(b.defines _ hx).1,mul_zero,
    sub_zero,smul_eq_mul,smul_eq_mul]
  exact mul_pos (by positivity) (mul_pos (mul_pos b.kp hr) hd)

lemma tilt_size (hr : 0 < r) (hx : x ∈ closure S) (h : -b.width*r ≤ b.f x) :
    -(1/2) ≤ b.tilt r x ∧ b.tilt r x ≤ 0 := by
  have hf : b.f x ≤ 0 := by
    by_cases hi : x ∈ S
    · exact b.sign.inside x hi
    exact (b.defines x ⟨hx,fun hh => hi (interior_subset hh)⟩).1.le
  have hw := (div_le_iff₀' hr).mpr (show -(b.f x) ≤ r*b.width by linarith only [h])
  have hk : b.width * (4*b.k) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) b.kp)).mp (min_le_right ..)
  have ht : 0 ≤ -b.f x/r := div_nonneg (neg_nonneg.mpr hf) hr.le
  have hd := hw.trans (show b.width ≤ 1 from min_le_left ..)
  have he : b.tilt r x = -b.k * ((-b.f x/r) + (-b.f x/r)^2) := by
    rw [tilt,Pi.smul_apply,smul_eq_mul,Function.comp_apply,curve]
    field_simp
    ring
  rw [he]
  have hi : (-b.f x/r)^2 ≤ -b.f x/r := pow_le_of_le_one ht hd (by decide)
  constructor
  · linarith only [hk,mul_le_mul_of_nonneg_left hi b.kp.le,mul_le_mul_of_nonneg_left hw b.kp.le]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.kp.le) (by positivity)

lemma tilt_strict (hr : 0 < r) (hs : r ≤ b.small) (hx : x ∈ S) (h : -b.width*r ≤ b.f x) :
    r^2 * lap (b.tilt r) x ≤ -2 := by
  have hf := b.sign.inside _ hx
  have h₀ : -r ≤ b.f x := by
    linarith only [h,mul_le_of_le_one_left hr.le (show b.width ≤ 1 from min_le_left ..)]
  have hl : (r-2*b.f x)*lap b.f x ≤ 3*r*b.B :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (b.lap_bound x hx))
      (by linarith : 0 ≤ r-2*b.f x)).trans
        (mul_le_mul_of_nonneg_right (by linarith) b.bp.le)
  have hk := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<5) b.bp)).mp
    (hs.trans (min_le_right ..))
  have he : -2 * gradSq b.f x + (r - 2*b.f x)*lap b.f x ≤ -b.c := by
    linarith only [b.gap x (subset_closure hx),hl,h₀,hk,le_mul_of_one_le_right hr.le b.large]
  rw [b.tilt_lap,mul_inv_cancel_left₀ (sq_pos_of_pos hr).ne']
  have hh : b.k*b.c = 2 := div_mul_cancel₀ _ b.pos.ne'
  linarith only [hh,mul_le_mul_of_nonneg_left he b.kp.le]

end Collar

end Tangential.Wall.Automatic
