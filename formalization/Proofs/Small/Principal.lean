module
public import Proofs.Chart.Finish
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Uniform graph bounds and solvability of the diagonal principal
part via the coercive bilinear form on the fixed mass space. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Real
open scoped RealInnerProductSpace
variable {c : Cells} (b : Frame c tau) {a : ℝ}

lemma sup3 (x : Space) : ‖b.B x‖ ≤ 3*‖x‖ := by
  have ht : 1 ≤ tau := by linarith only [Certificate.Chart.tau_bounds.1]
  have hi := inv_le_one_of_one_le₀ ht
  exact (b.B_bound x).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hi]⟩) (norm_nonneg _))

lemma prod_bound (x y : Space) : ‖b.prod x y‖ ≤ ‖b.B x‖ * ‖b.R y‖ := by
  change ‖pointMul (b.B x) (b.R y)‖ ≤ _
  rw [← massNorm_of_ae (pointMul_ae (b.B x) (b.R y))]
  exact (supField_mul (b.B x) (b.R y)).2

lemma prod3 (x y : Space) : ‖b.prod x y‖ ≤ 3*‖x‖*‖y‖ :=
  (prod_bound b x y).trans (mul_le_mul (sup3 b x) (b.R_bound y) (norm_nonneg _) (by positivity))

lemma K_pos (x : Space) : ‖b.angularOp x‖^2 ≤ ⟪b.angularOp x,x⟫ := by
  refine b.input_dense.induction_on (p:=fun y => ‖b.angularOp y‖^2 ≤ ⟪b.angularOp y,y⟫) x
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [b.angularOp_input,D.norm,pair_of_ae (D.ae _) (b.input_ae _)]
  have h := f.good.regular b.pos b.lines.isUpper
  change N tau (K f.val)^2 ≤ pair (some tau) (K f.val) (A c.upper f.val)
  rw [← h.tangential b.lines.isUpper.smooth,K,show N tau (-dy (dy f.val)) =
    N tau (dy (dy f.val)) by simpa using massNorm_smul (-1) h.base.yy]
  exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (b.lines.unit_coercive h.next.form)

lemma K_norm (x : Space) : ‖b.angularOp x‖ ≤ ‖x‖ := by
  have h := (K_pos b x).trans (real_inner_le_norm ..)
  nlinarith only [h,norm_nonneg x]

lemma principal_coercive (ha : 1 ≤ a) (x : Space) : ‖x‖^2 ≤ ⟪mainOp b a x,x⟫ := by
  rw [main_apply,inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha)
    ((sq_nonneg _).trans (K_pos b x)))

lemma main_bound (ha : 1 ≤ a) (x : Space) : ‖x‖ ≤ ‖mainOp b a x‖ := by
  have h := (principal_coercive b ha x).trans (real_inner_le_norm ..)
  nlinarith only [h,norm_nonneg (mainOp b a x)]

def principalForm (a : ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ := (innerSL ℝ).comp (mainOp b a)

lemma principal_ok (ha : 1 ≤ a) : IsCoercive (principalForm b a) :=
  ⟨1,zero_lt_one,fun x => by rw [one_mul,← sq]; exact principal_coercive b ha x⟩

def principalIso (ha : 1 ≤ a) := (principal_ok b ha).continuousLinearEquivOfBilin
lemma principal_eq (ha : 1 ≤ a) (x : Space) : principalIso b ha x = mainOp b a x :=
  ((principal_ok b ha).unique_continuousLinearEquivOfBilin (fun _ => rfl)).symm

lemma principal_inj (ha : 1 ≤ a) : Function.Injective (mainOp b a) := by
  intro x y h
  exact (principalIso b ha).injective (by rw [principal_eq,principal_eq,h])

end Tangential.Small
