module
public import Proofs.GrowingLine.Resolve

/-! Agreement of the oriented data and the Gaussian data at either line state. -/
@[expose] public noncomputable section
namespace Tangential.GrowingLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingAxis GrowingWeak GrowingODE

variable {a η : ℝ} {q r : Line} {f g : Field}

lemma reg (h : Scalar a q) : ContDiff ℝ ∞ q := by
  have he : deriv (deriv q) = fun t => a*q t := funext fun t => (h.2 t).deriv
  have hd' : Differentiable ℝ (deriv q) := fun x => (h.2 x).differentiableAt
  have H : ∀ n : ℕ, ContDiff ℝ n q ∧ ContDiff ℝ n (deriv q) := by
    intro n
    induction n with
    | zero => simp [h.1.continuous,hd'.continuous]
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,he]
      exact ⟨⟨h.1,by simp,ih.2⟩,hd',by simp,contDiff_const.mul ih.1⟩
  exact contDiff_infty.mpr fun n => (H n).1

lemma initial (h : Scalar a q) (hne : q ≠ 0) (z : ℝ) : ((q z,deriv q z) : Pt) ≠ 0 := by
  intro he
  rw [Prod.mk_eq_zero] at he
  exact hne (linear_Cauchy (P:=fun _ => a) continuous_const
    (fun x => (h.1 x).hasDerivAt) h.2 he.1 he.2)

lemma local_congr (h : f =ᵐ[volume] g) (t : ℝ) : localN f t = localN g t :=
  congrArg Real.sqrt (integral_congr_ae
    (ae_restrict_of_ae (h.mono fun _ he => congrArg (·^2) he)))

lemma gaussian_pos (hr : MemLp r 2) (hp : ∀ x, 0 < r x) :
    0 < coeff eGauss r := by
  have hh (x : ℝ) : 0 < r x * eGauss x := by
    rw [eGauss,Rank.E_norm]
    exact mul_pos (hp x) (div_pos (Rank.E_pos _) (Real.sqrt_pos.mpr (by
      have := Rank.B_pos; positivity)))
  have he : Function.support (fun x => r x * eGauss x) = univ :=
    eq_univ_of_forall fun x => (hh x).ne'
  rw [coeff,integral_pos_iff_support_of_nonneg (fun x => (hh x).le) (hr.integrable_mul Rank.e_l2),
    he]
  exact isOpen_univ.measure_pos volume univ_nonempty

lemma axis_data (hr : coeff r r = 1) (q : Line) (η z : ℝ) :
    data (liftLine r) (tensor r q) η z = (q z,deriv q z) := by
  have he : proj (liftLine r) (tensor r q) = q := by
    ext t
    simp only [proj,tensor,liftLine,mul_right_comm (r _) (q _),integral_mul_const]
    unfold coeff at hr
    rw [hr,one_mul]
  rw [data,he,dy_line]
  simp [proj]

lemma axis_oriented (hr : coeff r r = 1) (q : Line) (z : ℝ) :
    oriented (liftLine r) (tensor r q) z = sectionData (tensor r q) z ∧
    sectionData (tensor r q) z = coeff eGauss r • (q z,deriv q z) := by
  have he : proj (liftLine eGauss) (liftLine r) = fun _ => coeff eGauss r := rfl
  have hd : sectionData (tensor r q) z = coeff eGauss r • (q z,deriv q z) := by
    simp only [sectionData,dy_tensor,tensor,coeff,mul_right_comm (r _) _ (eGauss _),
      integral_mul_const,Prod.smul_mk,smul_eq_mul]
  refine ⟨?_,hd⟩
  simp only [hd,oriented,he,axis_data hr,deriv_const',zero_mul,add_zero,
    Prod.smul_mk,smul_eq_mul]

lemma avoids_self {x : Pt} (h : x ≠ 0) : Avoids x x := by
  intro t _
  rwa [← add_smul,sub_add_cancel,one_smul]

lemma line_avoids (hr : coeff r r = 1) (hm : MemLp r 2) (hp : ∀ x, 0 < r x)
    (h : Scalar a q) (hne : q ≠ 0) (z : ℝ) :
    Avoids (oriented (liftLine r) (tensor r q) z) (sectionData (tensor r q) z) := by
  obtain ⟨he,hd⟩ := axis_oriented hr q z
  rw [he,hd]
  exact avoids_self (smul_ne_zero (gaussian_pos hm hp).ne' (initial h hne z))

end Tangential.GrowingLine

