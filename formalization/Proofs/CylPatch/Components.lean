module
public import Proofs.CylPatch.Graph

/-! Exact commutation identities for the five spatial derivatives and the localized value. -/
@[expose] public noncomputable section
namespace Tangential.CylPatch
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylBase CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a C r s k : ℝ} {f u v w : Field} {m : SupField}
  {x y z : H T} {b : Frame c T}

variable {R S : ℝ} {p t q : Pt} {χ η ζ : Field} {n : ℕ}

variable {d e j k₁ : SupField}

variable (b : Frame c T) (hχ : Strip T R χ) (t : Pt) (x : H T)

def extra (i : Fin 7) : H T →L[ℝ] H T :=
  ![0,low b hχ.first t,low b hχ.second t,
    low b hχ.first.first t + (2:ℝ) • part b hχ.first 1 t,
    low b hχ.second.first t + part b hχ.first 2 t + part b hχ.second 1 t,
    low b hχ.second.second t + (2:ℝ) • part b hχ.second 2 t,0] i

lemma value (p : Pt) : b.B (graph b hχ t x) p = χ p * b.B x (p+t) := by
  refine b.input_dense.induction_on
    (p:=fun x => b.B (graph b hχ t x) p = χ p * b.B x (p+t)) x
    (isClosed_eq ((b.at_point p).comp (graph b hχ t).continuous)
      (continuous_const.mul (b.at_point _))) ?_
  intro u
  rw [graph_input,b.B_val,b.B_val]
  rfl

lemma extra_ae (u : D T) (i : Fin 7) (hi : i ≠ 6) :
    ⇑(extra b hχ t i (b.input u)) =ᵐ[μ T]
      graphData (χ * push u.val t) i - χ * push (graphData u.val i) t := by
  have hf := (smooth_core u.good).push t
  fin_cases i
  · change ⇑(0 : H T →L[ℝ] H T) (b.input u) =ᵐ[μ T] χ * push u.val t - χ * push u.val t
    rw [sub_self,zero_apply]
    exact Lp.coeFn_zero ..
  · refine (low_ae b hχ.first t u).trans (EventuallyEq.of_eq ?_)
    change _ = dx _ - χ * push (dx u.val) t
    rw [dx_mul hχ.diff hf.diff,push_x,add_sub_cancel_right]
  · refine (low_ae b hχ.second t u).trans (EventuallyEq.of_eq ?_)
    change _ = dy _ - χ * push (dy u.val) t
    rw [dy_mul hχ.diff hf.diff,push_y,add_sub_cancel_right]
  · refine ((Lp.coeFn_add ..).trans ((low_ae b hχ.first.first t u).add
      ((Lp.coeFn_smul ..).trans ((part_ae b hχ.first t 1 u).const_smul (2:ℝ))))).trans
      (EventuallyEq.of_eq ?_)
    change dx (dx χ) * push u.val t + (2:ℝ) • (dx χ * push (dx u.val) t) =
      dx (dx (χ * push u.val t)) - χ * push (dx (dx u.val)) t
    rw [dx_mul hχ.diff hf.diff,dx_add (hχ.first.diff.mul hf.diff) (hχ.diff.mul hf.first.diff),
      dx_mul hχ.first.diff hf.diff,dx_mul hχ.diff hf.first.diff,push_x,push_x]
    funext p
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · refine ((Lp.coeFn_add ..).trans (((Lp.coeFn_add ..).trans
      ((low_ae b hχ.second.first t u).add (part_ae b hχ.first t 2 u))).add
        (part_ae b hχ.second t 1 u))).trans (EventuallyEq.of_eq ?_)
    change dx (dy χ) * push u.val t + dx χ * push (dy u.val) t + dy χ * push (dx u.val) t =
      dx (dy (χ * push u.val t)) - χ * push (dx (dy u.val)) t
    rw [dy_mul hχ.diff hf.diff,dx_add (hχ.second.diff.mul hf.diff) (hχ.diff.mul hf.second.diff),
      dx_mul hχ.second.diff hf.diff,dx_mul hχ.diff hf.second.diff,push_y,push_x,push_x]
    abel
  · refine ((Lp.coeFn_add ..).trans ((low_ae b hχ.second.second t u).add
      ((Lp.coeFn_smul ..).trans ((part_ae b hχ.second t 2 u).const_smul (2:ℝ))))).trans
      (EventuallyEq.of_eq ?_)
    change dy (dy χ) * push u.val t + (2:ℝ) • (dy χ * push (dy u.val) t) =
      dy (dy (χ * push u.val t)) - χ * push (dy (dy u.val)) t
    rw [dy_mul hχ.diff hf.diff,dy_add (hχ.second.diff.mul hf.diff) (hχ.diff.mul hf.second.diff),
      dy_mul hχ.second.diff hf.diff,dy_mul hχ.diff hf.second.diff,push_y,push_y]
    funext p
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · exact False.elim (hi rfl)

lemma component_eq (i : Fin 7) (hi : i ≠ 6) :
    b.component i (graph b hχ t x) = part b hχ i t x + extra b hχ t i x := by
  refine b.input_dense.induction_on
    (p:=fun x => b.component i (graph b hχ t x) = part b hχ i t x + extra b hχ t i x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [graph_input,← sub_eq_iff_eq_add']
  apply Lp.ext
  exact (Lp.coeFn_sub ..).trans
    (((b.graph_ae (CylStrip.clip hχ (smooth_core u.good) t) i).sub
      (part_ae b hχ t i u)).trans (extra_ae b hχ t u i hi).symm)

end Tangential.CylPatch
