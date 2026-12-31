module
public import Proofs.TrialWeak.Panel

/-! Root mean square estimates using the seven saved residual bounds separately. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Finset
variable {f g : Field}

def rms (f : Field) := √(avg (fun x => f x ^ 2))

lemma rms_sq (f : Field) : rms f ^ 2 = avg (fun p => f p^2) := by
  refine Real.sq_sqrt (div_nonneg ?_ tau_pos.le)
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma rms_eq (hf : Wall.L Certificate.box f) : rms f = ‖hf.toLp f‖ / √tau := by
  unfold rms avg
  rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),← Real.sqrt_sq (norm_nonneg _),
    Wall.sq_eq hf.coeFn_toLp]
  rfl

lemma rms_add (hf : Continuous f) (hg : Continuous g) : rms (f+g) ≤ rms f + rms g := by
  have h₁ : Wall.L Certificate.box f :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr (box_int (hf.pow _))
  have h₂ : Wall.L Certificate.box g :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr (box_int (hg.pow _))
  rw [rms_eq (h₁.add h₂),rms_eq h₁,rms_eq h₂,← add_div,h₁.toLp_add h₂]
  exact div_le_div_of_nonneg_right (norm_add_le ..) (Real.sqrt_nonneg _)

lemma rms_mul (a : ℝ) (f : Field) : rms (a • f) = |a| * rms f := by
  simp only [rms,Pi.smul_apply,smul_eq_mul,mul_pow,avg_const,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

lemma rms_poly {t : ℝ} (ht : |t| ≤ 1) (F : ℕ → Field) (hf : ∀ i, Continuous (F i)) (m : ℕ) :
    rms (fun x => poly m (fun i => F i x) t) ≤ ∑ i ∈ range m, rms (F i) := by
  induction m with
  | zero => simp [poly,rms,avg]
  | succ n ih =>
    have he : (fun x => poly (n+1) (fun i => F i x) t) =
        (fun x => poly n (fun i => F i x) t) + t^n • F n := by
      ext p; simp [poly,sum_range_succ]
    rw [he,sum_range_succ]
    refine (rms_add (cont_poly n F hf t) ((hf n).const_smul (t^n))).trans (add_le_add ih ?_)
    rw [rms_mul,abs_pow]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)

def major (B : ℕ → ℤ) (i : ℕ) : ℤ := (B i).toNat.sqrt.succ

lemma major_pos (B : ℕ → ℤ) (i : ℕ) : (0:ℝ) ≤ major B i := by
  unfold major
  positivity

lemma major_sq (B : ℕ → ℤ) (i : ℕ) : (B i:ℝ) ≤ (major B i:ℝ)^2 := by
  have hh := Nat.lt_succ_sqrt' (B i).toNat
  have he : B i ≤ major B i ^ 2 := (Int.self_le_toNat _).trans (by unfold major; exact_mod_cast hh.le)
  exact_mod_cast he

lemma rms_bound {v : Panel} {B : ℕ → ℤ} (hf : v.grid.Fits v.u) (i : ℕ)
    (hi : v.check i (B i) = true) :
    rms (v.part i) ≤ (major B i : ℝ) * (D:ℝ)^2 / 10^12 := by
  apply le_of_sq_le_sq _ (by have := major_pos B i; positivity)
  rw [rms_sq]
  refine (Panel.check_bound hf hi).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (major_sq B i)
    (show 0 ≤ (D:ℝ)^4 by positivity)) (by positivity : (0:ℝ) ≤ 10^24)).trans_eq (by ring)

end Tangential.Certificate.TrialBound
