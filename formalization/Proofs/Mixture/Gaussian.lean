module
public import Proofs.Mixture.Axis
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian section averages in the same normalization as Waves.Normal. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {b : ℝ} {f : Field}

lemma NormalBound.const (a : ℝ) : NormalBound (fun _ => a) :=
  NormalBound.bounded continuous_const (B := |a|) (fun _ => le_rfl)
lemma NormalBound.fst : NormalBound Prod.fst := by
  refine ⟨continuous_fst,1,zero_le_one,1,one_pos,fun _ x => ?_⟩
  rw [one_mul,one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
lemma NormalBound.pow (h : NormalBound f) (n : ℕ) : NormalBound (fun x => f x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact NormalBound.const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma gaussian_eq (b s : ℝ) : gaussian b s = Real.exp (-(b/2)*s^2) := by
  unfold gaussian; congr 1; ring
lemma gaussian_deriv (b s : ℝ) :
    HasDerivAt (gaussian b) (-b*s*gaussian b s) s := by
  convert ((((hasDerivAt_id' s).fun_pow 2).const_mul (-b)).div_const 2).exp using 1 <;> try rfl
  simp only [gaussian,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma gaussian_int (b : ℝ) : ∫ s, gaussian b s = Real.sqrt (tau/b) := by
  simp only [gaussian_eq]
  rw [integral_gaussian,tau,show Real.pi/(b/2) = 2*Real.pi/b by ring]

lemma gaussian_decay (hb : 0 < b) : NormalDecay (liftLine (gaussian b)) := by
  have hc : Continuous (gaussian b) :=
    continuous_iff_continuousAt.mpr fun _ => (gaussian_deriv _ _).continuousAt
  refine ⟨hc.comp continuous_fst,fun a _ => ⟨Real.exp (a^2/(2*b)),Real.exp_pos _,fun i x => ?_⟩⟩
  change |gaussian b x.1| ≤ _
  rw [abs_of_pos (gaussian_pos _ _),gaussian,← Real.exp_add,Real.exp_le_exp]
  have h := sq_nonneg (b*|x.1| - a)
  rw [sub_sq,mul_pow,sq_abs] at h
  field_simp
  linarith only [h]

namespace Mixture
def rho (b s : ℝ) := Real.sqrt (b/tau)*gaussian b s
def avg (b : ℝ) (f : Field) := sectionInt (liftLine (rho b) * f)

lemma rho_deriv (b s : ℝ) : HasDerivAt (rho b) (-b*s*rho b s) s := by
  convert (gaussian_deriv b s).const_mul (Real.sqrt (b/tau)) using 1 <;> try rfl
  rw [rho]; ring
lemma rho_pos (hb : 0 < b) (s : ℝ) : 0 < rho b s :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hb (by unfold tau; positivity))) (gaussian_pos _ _)
lemma rho_decay (hb : 0 < b) : NormalDecay (liftLine (rho b)) := (gaussian_decay hb).scale _
lemma rho_int (hb : 0 < b) : Integrable (rho b) := (rho_decay hb).slice 0
lemma rho_total (hb : 0 < b) : ∫ s, rho b s = 1 := by
  have ht : 0 < tau := by unfold tau; positivity
  unfold rho
  rw [integral_const_mul,gaussian_int,← Real.sqrt_mul (by positivity),
    show b/tau*(tau/b) = 1 by field_simp,Real.sqrt_one]

lemma rho_gaussian (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s, rho b s * gaussian t s = 1/Real.sqrt (1+t/b) := by
  have hh (s : ℝ) : rho b s * gaussian t s = Real.sqrt (b/tau)*gaussian (b+t) s := by
    rw [rho,mul_assoc,gaussian,gaussian,gaussian,← Real.exp_add]
    congr 2; ring
  have hτ : 0 < tau := by unfold tau; positivity
  have hp : 0 < b+t := by positivity
  simp_rw [hh]
  rw [integral_const_mul,gaussian_int,← Real.sqrt_mul (by positivity),one_div,← Real.sqrt_inv]
  congr 1; field_simp

lemma avg_deriv (hb : 0 < b) (hf : NormalBound f) (hg : NormalBound (dy f))
    (hd : Differentiable ℝ f) (z : ℝ) : HasDerivAt (avg b f) (avg b (dy f) z) z :=
  ((rho_decay hb).mul hf).integral_deriv ((rho_decay hb).mul hg)
    (fun s t => (slice_y hd (s,t)).const_mul (rho b s)) z

end Mixture
end Tangential

