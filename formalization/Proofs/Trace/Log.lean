module
public import Proofs.Trace.Regular

/-! Bounded test fields from a smooth supersolution, possibly changing sign
away from the half-plane of interest. -/
@[expose] public noncomputable section
namespace Tangential
open MeasureTheory Set Filter
open scoped Topology ContDiff

lemma Allowed.comp_line {t : Option ℝ} {f : Field} (hf : Allowed t f) (p : Line) :
    Allowed t (p ∘ f) := by
  cases t with
  | none => trivial
  | some T => exact ⟨hf.1,funext fun x => congrArg p (congrFun hf.2 x)⟩

namespace Ground

structure Regular (t : Option ℝ) (u : Field) : Prop where
  reg : ContDiff ℝ 2 u
  per : Allowed t u
  x : BoundedField (dx u)
  y : BoundedField (dy u)
  xx : BoundedField (dx (dx u))
  yy : BoundedField (dy (dy u))

def X (ε : ℝ) (u : Field) := (inv ε ∘ u)*dx u
def Y (ε : ℝ) (u : Field) := (inv ε ∘ u)*dy u

variable {u : Field} {t : Option ℝ} {ε : ℝ} (h : Regular t u) (he : 0 < ε)
include he

lemma bval (u : Field) : BoundedField (inv ε ∘ u) := ⟨_,fun x _ => bound he (u x)⟩
lemma bder (u : Field) : BoundedField (deriv (inv ε) ∘ u) := by
  obtain ⟨C,hC⟩ := bound_deriv he
  exact ⟨C,fun x _ => hC _⟩

include h
lemma reg : ContDiff ℝ 2 (inv ε ∘ u) := ((smooth he).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).comp h.reg

lemma x_eq : dx (inv ε ∘ u) = (deriv (inv ε) ∘ u)*dx u := by
  funext x
  exact ((((smooth he).differentiable (by simp) (u x)).hasDerivAt).comp x.1
    (slice_x (h.reg.differentiable (by decide)) x)).deriv
lemma y_eq : dy (inv ε ∘ u) = (deriv (inv ε) ∘ u)*dy u := by
  funext x
  exact ((((smooth he).differentiable (by simp) (u x)).hasDerivAt).comp x.2
    (slice_y (h.reg.differentiable (by decide)) x)).deriv

lemma dx_X : dx (X ε u) =
    (deriv (inv ε) ∘ u)*dx u*dx u + (inv ε ∘ u)*dx (dx u) := by
  rw [X,dx_mul ((reg h he).differentiable (by decide)) (diff_dx h.reg),x_eq h he]
lemma dy_Y : dy (Y ε u) =
    (deriv (inv ε) ∘ u)*dy u*dy u + (inv ε ∘ u)*dy (dy u) := by
  rw [Y,dy_mul ((reg h he).differentiable (by decide)) (diff_dy h.reg),y_eq h he]

lemma test_x : Multiplier t (1,0) (X ε u) (dx (X ε u)) := by
  refine Multiplier.x (((reg h he).of_le (by decide : (1:ℕ∞ω) ≤ 2)).mul
    (contDiff_dx h.reg (by decide))) ((h.per.comp_line _).mul h.per.dx)
      ((bval he _).mul h.x) ?_
  rw [dx_X h he]
  exact (((bder he _).mul h.x).mul h.x).add ((bval he _).mul h.xx)

lemma test_y : Multiplier t (0,1) (Y ε u) (dy (Y ε u)) := by
  refine Multiplier.y (((reg h he).of_le (by decide : (1:ℕ∞ω) ≤ 2)).mul
    (contDiff_dy h.reg (by decide))) ((h.per.comp_line _).mul
      (h.per.dy (h.reg.differentiable (by decide)))) ((bval he _).mul h.y) ?_
  rw [dy_Y h he]
  exact (((bder he _).mul h.y).mul h.y).add ((bval he _).mul h.yy)

lemma correction_eq {x : Pt} (hx : 0 ≤ u x) :
    correction (X ε u) (Y ε u) x = lap u x / (ε+u x) := by
  rw [correction,dx_X h he,dy_Y h he]
  simp only [X,Y,Pi.add_apply,Pi.mul_apply,Function.comp_apply,der he hx,val he hx,lap]
  ring

end Ground
end Tangential

