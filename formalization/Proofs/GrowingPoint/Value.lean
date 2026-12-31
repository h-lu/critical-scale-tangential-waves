module
public import Proofs.GrowingPoint.Embedding

/-! The controlled moving-window mass of a homogeneous solution bounds its value with exactly the same exponent. -/
@[expose] public noncomputable section
namespace Tangential.GrowingPoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE MovingTest

variable {f V W : Field} {ν B : ℝ} {c : Cells}

lemma value (hf : ContDiff ℝ ∞ f) (h : Bound ν f)
    (hx : Bound ν (dx f)) (hy : Bound ν (dy f)) (hm : Bound ν (dx (dy f))) :
    ∃ C > 0, ∀ x, |f x| ≤ C * exp (ν*|x.2|) := by
  let p := patch (1/2)
  have hp : Bump p := bump.1
  have h₁ : (fun t => dx (loc p f t)) = loc p (dx f) := funext (loc_x hp hf)
  have h₂ : (fun t => dy (loc p f t)) = loc (deriv p) f + loc p (dy f) :=
    funext (loc_y hp hf)
  have h₃ : (fun t => dx (dy (loc p f t))) =
      loc (deriv p) (dx f) + loc p (dx (dy f)) := by
    ext t
    rw [loc_y hp hf,dx_add ((loc_smooth hp.der hf t).differentiable (by simp))
      ((loc_smooth hp (dy_smooth hf) t).differentiable (by simp)),loc_x hp.der hf,
      loc_x hp (dy_smooth hf)]
    rfl
  have hq := point (loc_smooth hp hf) (h p hp)
    (by rw [h₁]; exact hx _ hp) (by
      rw [h₂]
      exact (h _ hp.der).sum_sq (hy _ hp) (fun t => (loc_smooth hp.der hf t).continuous)
        (fun t => (loc_smooth hp (dy_smooth hf) t).continuous)) (by
      rw [h₃]
      exact (hx _ hp.der).sum_sq (hm _ hp) (fun t => (loc_smooth hp.der (dx_smooth hf) t).continuous)
        (fun t => (loc_smooth hp (dx_smooth (dy_smooth hf)) t).continuous))
  obtain ⟨C,hC,hb⟩ := hq
  refine ⟨C,hC,fun x => ?_⟩
  simpa only [loc,window,transverse,Pi.mul_apply,sub_self,p,bump.2,one_mul] using hb x.2 x

lemma lap_y_bound (hf : ContDiff ℝ ∞ f) (he : lap f = V*f) (hv : Differentiable ℝ V)
    (hb : 0 < B) (hV : ∀ x, -B ≤ V x) (hd : ∀ x, |dy V x| ≤ B) (x : Pt) :
    -(dy f x * lap (dy f) x) ≤ 2*B*((dy f x)^2 + (f x)^2) := by
  rw [lap_dy hf,he,dy_mul hv (hf.differentiable (by simp)),Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
  have ht : -(dy V x * (dy f x * f x)) ≤ B*((dy f x)^2 + (f x)^2) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hd x) (by
      nlinarith only [sq_nonneg (|dy f x| - |f x|),sq_abs (dy f x),
        sq_abs (f x),sq_nonneg (dy f x),sq_nonneg (f x)]) (by positivity) hb.le
  linarith only [ht,mul_le_mul_of_nonneg_right (hV x) (sq_nonneg (dy f x)),
    mul_nonneg hb.le (sq_nonneg (f x))]

theorem pointwise (hf : ContDiff ℝ ∞ f) (he : lap f = V*f) (hv : Differentiable ℝ V)
    (hb : 0 < B) (hV : ∀ x, -B ≤ V x) (hd : ∀ x, |dy V x| ≤ B) (hs : OnStrips f)
    (hw : Controlled f (fun t => ν*|t|)) :
    ∃ C > 0, ∀ x, |f x| ≤ C * exp (ν*|x.2|) := by
  have hh := bound hf.continuous hs hw
  have ha (x) : -(f x * lap f x) ≤ B*(f x^2 + f x^2) := by
    rw [he,Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_right (hV x) (sq_nonneg (f x)),
      mul_nonneg hb.le (sq_nonneg (f x))]
  have hk := gradient hf hf hh hh hb ha
  have hm := gradient (dy_smooth hf) hf hk.2 hh (mul_pos two_pos hb) (lap_y_bound hf he hv hb hV hd)
  exact value hf hh hk.1 hk.2 hm.1

end Tangential.GrowingPoint

