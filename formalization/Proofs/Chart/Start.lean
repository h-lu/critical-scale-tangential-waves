module
public import Proofs.Chart.Model
public import Proofs.Chart.Frequency

/-! Identification of the initial profiles with the normal trial
and a pure first harmonic. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Finset Real Galerkin Tangential.Small Spectral

lemma start_eq (s : Bool) (f : ℕ → ℕ → ℤ) (p : Pt) :
    chart.W s f 0 p = synth 51 13 f (endpoint (chart.u s) (-1)) p / D := by
  have h := predict_eq 51 (n:=13) (u:=chart.u s) (verified s).shape.2 f (-1) p
  rw [(verified s).dim,Int.cast_neg,Int.cast_one] at h
  rw [Data.W,show r 0 = -1 by norm_num [r]]
  exact h

lemma start_coeff {i j : ℕ} (hi : i < 51) (hj : j < 13) :
    endpoint (chart.u false) (-1) i j = atRow nl i j ∧
    (j ≠ 1 → endpoint (chart.u true) (-1) i j = 0) := by
  have h := every_spec.mp (every_spec.mp atLeft j hj) i hi
  rw [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,fun hj => beq_iff_eq.mp (by simpa only [ite_eq_right hj] using h.2)⟩

lemma X_start : chart.w false 0 = liftLine X₀ := by
  rw [← normal_phys 1,Data.w]
  refine congrArg (physical 1) ?_
  ext p
  rw [start_eq,center,show ng.m = 51 from rfl,eval_eq 51 (l:=nl) (n:=13) (by decide)]
  refine congrArg (fun a : ℝ => a / D) ?_
  unfold synth
  exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
    congrArg (fun a : ℤ => (unit j i:ℝ)*basis p i j*a)
      (start_coeff (mem_range.mp hi) (mem_range.mp hj)).1

def firstVal (x : ℝ) := (∑ i ∈ range 51, 4*cos (i*(π*x))*
  endpoint (chart.u true) (-1) i 1)/(D:ℝ)

lemma first_id {f : ℕ → ℕ → ℤ} (hf : ∀ i, f 1 i = 1) (p : Pt) :
    chart.W true f 0 p = firstVal p.1 * cos p.2 := by
  rw [start_eq,synth,sum_eq_single_of_mem 1 (by decide : 1 ∈ range 13)]
  · rw [firstVal,div_mul_eq_mul_div,sum_mul]
    refine congrArg (fun a : ℝ => a / D) ?_
    refine sum_congr rfl fun i _ => ?_
    rw [hf,basis,Int.cast_one,Nat.cast_one,one_mul,one_mul]; ring
  intro j hj hj'
  refine sum_eq_zero fun i hi => ?_
  rw [(start_coeff (mem_range.mp hi) (mem_range.mp hj)).2 hj',Int.cast_zero,mul_zero]

lemma G_first (p : Pt) : chart.w true 0 p = chart.w true 0 (p.1,0)*cos p.2 := by
  simp only [Data.w,physical_apply,first_id (f:=unit) (fun _ => rfl),one_mul,cos_zero,mul_one]
  split <;> simp

lemma G_positive : 1 < chart.w true 0 (0,0) := by
  have hh : (D:ℝ) < yAt chart := by exact_mod_cast positive
  have he : firstVal 0 = (yAt chart:ℝ)/D := by
    simp only [firstVal,mul_zero,cos_zero,mul_one,yAt,total_eq]
    push_cast
    rw [mul_sum]
  rw [Data.w,physical_apply]
  norm_num only [abs_zero,show (0:ℝ) ≤ 9 by norm_num,ite_true,zero_div,mul_zero,
    first_id (f:=unit) (fun _ => rfl),he,cos_zero,mul_one]
  exact (one_lt_div (by rw [D_cast]; positivity)).mpr hh

lemma K_start : K (chart.w true 0) = chart.w true 0 := by
  rw [Data.w,k_cut (verifiedY.modes 0)]
  refine congrArg (physical 1) ?_
  ext p
  rw [first_id (f:=angle) (fun _ => rfl),first_id (f:=unit) (fun _ => rfl)]

variable {c : Cells} (b : Frame c tau)

abbrev X (t : ℝ) := verifiedX.vec b t
abbrev Y (t : ℝ) := verifiedY.vec b t
abbrev G := Y b 0

lemma X_eq : (b.B (X b 0):Field) = liftLine X₀ := (verifiedX.graph b 0).1.trans X_start

lemma KG : b.angularOp (G b) = b.R (G b) := by
  have h := verifiedY.graph b 0
  have hh := h.2.2
  rw [K_start] at hh
  exact hh.eq h.val

lemma G_bound : 35/10 ≤ ‖b.R (G b)‖ := by
  rw [← KG]
  exact verifiedY.K_lower b Yfloor

end Tangential.Certificate.Chart
