module
public import Proofs.GrowingPoint.Window

/-! A localized gradient estimate proved by testing the Laplacian of the weighted square. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest

variable {ν B : ℝ} {p : Line} {f g : Field}

lemma loc_smooth (hp : Bump p) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (loc p f t) := (hp.smooth t).mul hf

lemma loc_x (hp : Bump p) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    dx (loc p f t) = loc p (dx f) t := by
  rw [loc,dx_mul ((hp.smooth t).differentiable (by simp)) (hf.differentiable (by simp)),hp.x,
    zero_mul,zero_add]
  rfl

lemma loc_y (hp : Bump p) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    dy (loc p f t) = loc (deriv p) f t + loc p (dy f) t := by
  rw [loc,dy_mul ((hp.smooth t).differentiable (by simp)) (hf.differentiable (by simp)),hp.y]
  rfl

def error (B : ℝ) (p : Line) (f g : Field) : ℝ → Field :=
  (2*B) • (square (loc p f) + square (loc p g)) +
    (14:ℝ) • square (loc (deriv p) f) + square (loc p f) + square (loc (deriv (deriv p)) f)

lemma estimate (hp : Bump p) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, -(f x * lap f x) ≤ B*(f x^2 + g x^2)) (t : ℝ) (x : Pt) :
    (loc p (dx f) t x)^2 + (loc p (dy f) t x)^2 ≤
      lap (square (loc p f) t) x + error B p f g t x := by
  have hx := (loc_smooth hp hf t).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hv : square (loc p f) t = loc p f t * loc p f t := by ext; simp [square,sq]
  rw [hv,lap_mul hx hx,loc_x hp hf,loc_y hp hf]
  unfold loc
  rw [lap_mul ((hp.smooth t).of_le (by simp)) (hf.of_le (by simp)),hp.x,hp.y,hp.lap]
  simp only [error,square,loc,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  have ht := mul_le_mul_of_nonneg_left (h x) (sq_nonneg (window p t x))
  linarith only [ht,sq_nonneg (window p t x * dx f x),
    sq_nonneg (window p t x * dy f x + 4*window (deriv p) t x * f x),
    sq_nonneg ((window p t x + window (deriv (deriv p)) t x)*f x)]

lemma gradient (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : Bound ν f) (hv : Bound ν g) (hb : 0 < B)
    (h : ∀ x, -(f x * lap f x) ≤ B*(f x^2 + g x^2)) :
    Bound ν (dx f) ∧ Bound ν (dy f) := by
  have hh (p) (hp : Bump p) :
      IntegralBound ν (fun t => lap (square (loc p f) t) + error B p f g t) := by
    have hi : IntegralBound ν (error B p f g) :=
      (((((hu p hp).add (hv p hp)).scale (mul_pos two_pos hb)).add
        ((hu _ hp.der).scale (by norm_num : (0:ℝ) < 14))).add (hu p hp)).add (hu _ hp.der.der)
    have hc (t) : Continuous (error B p f g t) := by
      have hd := (loc_smooth hp hf t).continuous
      have he := (loc_smooth hp hg t).continuous
      have hk := (loc_smooth hp.der hf t).continuous
      have hm := (loc_smooth hp.der.der hf t).continuous
      exact ((((hd.pow 2).add (he.pow 2)).const_smul (2*B)).add
        ((hk.pow 2).const_smul (14:ℝ)) |>.add (hd.pow 2)).add (hm.pow 2)
    exact hi.lap hc (fun t => ((loc_smooth hp hf t).pow 2).of_le (by simp))
      (hu p hp).1 (fun t x => (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (estimate hp hf h t x))
  constructor
  · exact fun p hp => (hh p hp).lower (fun t => ((loc_smooth hp
      (dx_smooth hf) t).continuous.pow 2)) (fun _ _ => sq_nonneg _) (fun t x =>
        (le_add_of_nonneg_right (sq_nonneg _)).trans (estimate hp hf h t x))
  exact fun p hp => (hh p hp).lower (fun t => ((loc_smooth hp
    (dy_smooth hf) t).continuous.pow 2)) (fun _ _ => sq_nonneg _) (fun t x =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (estimate hp hf h t x))

end Tangential.GrowingPoint

