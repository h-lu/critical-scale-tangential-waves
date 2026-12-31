module
public import Proofs.Automatic.Super

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def cut : Field := (fun _ => radius^2) - rad2 0
def trial (v : Field) := cut * (v+level)
lemma cut_reg : ContDiff ℝ ∞ cut := contDiff_const.sub (smooth_rad2 0)
lemma cut_lap (z : Pt) : lap cut z = -4 := by
  rw [cut,lap_sub contDiffAt_const (c2 (smooth_rad2 0)).contDiffAt,lap_const,Pi.zero_apply,
    lap_rad2,zero_sub]

variable {z : Pt} {K δ ε : ℝ} {v F : Field}

lemma cut_grad (hz : rad2 0 z ≤ radius^2) : |dx cut z| ≤ 1 ∧ |dy cut z| ≤ 1 := by
  have hx : dx (fun _ : Pt => radius^2) z = 0 := (hasDerivAt_const z.1 _).deriv
  have hy : dy (fun _ : Pt => radius^2) z = 0 := (hasDerivAt_const z.2 _).deriv
  rw [cut,dx_sub (differentiable_const _) ((smooth_rad2 0).differentiable (by simp)),
    dy_sub (differentiable_const _) ((smooth_rad2 0).differentiable (by simp)),Pi.sub_apply,Pi.sub_apply,
    hx,hy,dx_rad2,dy_rad2,zero_sub,zero_sub,abs_neg,abs_neg,abs_mul,abs_mul,abs_of_pos two_pos]
  constructor <;> linarith only [radius_small,(disk_coords radius_pos hz).1,(disk_coords radius_pos hz).2]

lemma level_grad (hz : z ∈ box) : |dx level z| ≤ 2 ∧ |dy level z| ≤ 2 := by
  rw [level_x,level_y,abs_le,abs_le,j]
  constructor <;> constructor <;> linarith only [i_bound hz,hz.2.1,hz.2.2]

lemma mixed_bound {x y z M : ℝ} (he : 0 < ε) (hu : ε ≤ 1/8)
    (hx : |x| ≤ 1) (hy : ε*|y| ≤ M) (hz : |z| ≤ 2) :
    -(M+1) ≤ ε * (x * (y+z)) := by
  have ha := mul_le_mul_of_nonneg_left (abs_add_le y z) he.le
  have hb := mul_le_mul_of_nonneg_left hz he.le
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg (y+z)) hx) he.le
  have hd := neg_le_abs (ε * (x*(y+z)))
  rw [abs_mul,abs_mul,abs_of_pos he] at hd
  linarith only [ha,hb,hc,hd,hy,hu]

def expense (K ε : ℝ) := ε^2*(4*(K+2)) + ε*(4*(cost K+1))

lemma Ready.trial_bound (b : Ready K δ ε v F) (hz : rad2 0 z ≤ radius^2) :
    lin ε (potential v) (trial v) z ≤ radius^2*δ + expense K ε := by
  have hi := region_in first_in (disk_in hz).1
  have hi' := inner_sub hi
  have hx := mixed_bound b.ep b.short (cut_grad hz).1 (b.grad b.short hi).1 (level_grad hi').1
  have hy := mixed_bound b.ep b.short (cut_grad hz).2 (b.grad b.short hi).2 (level_grad hi').2
  have hu := add_le_add ((le_abs_self _).trans (b.bound z hi')) (level_bound hi').2
  have hl := b.plus hi'
  have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ cut z from sub_nonneg.mpr hz)
  have ht : cut z ≤ radius^2 := sub_le_self _ (rad2_nonneg _ _)
  unfold lin at he
  rw [lin,trial,lap_mul (g:=v+level) (c2 cut_reg) (c2 (b.reg.add level_reg)),cut_lap,Pi.mul_apply,
    dx_add (b.reg.differentiable (by simp)) (level_reg.differentiable (by simp)),
    dy_add (b.reg.differentiable (by simp)) (level_reg.differentiable (by simp)),expense]
  simp only [Pi.add_apply] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right ht b.dp.le,
    mul_le_mul_of_nonneg_left hx b.ep.le,mul_le_mul_of_nonneg_left hy b.ep.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg ε)]

end Tangential.Wall.Automatic
