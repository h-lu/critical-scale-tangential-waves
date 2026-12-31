module
public import Proofs.Chart.Replace
public import Proofs.Chart.Join

/-! The two equations now have genuine, uniformly small residuals
in the fixed angular mass space. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Chart
open Galerkin Real Tangential.Small
variable {c : Cells} (b : Frame c tau) {t u : ℝ}

def state (s : Bool) (t : ℝ) := (verified s).vec b t

def error (s : Bool) (t : ℝ) :=
  mainOp b (chart.freq t) (state b s t) -
    d s • b.prod (X b t) (state b s t) - z s t • b.prod (Y b t) (Y b t)

lemma errorX (t : ℝ) :
    error b false t = mainOp b (chart.freq t) (X b t) -
      b.prod (X b t) (X b t) - t • b.prod (Y b t) (Y b t) := by
  rw [error,d,ite_eq_right (by decide),one_smul]
  rfl

lemma errorY (t : ℝ) : error b true t = Tangential.Small.P b (chart.freq t) (X b t) (Y b t) := by
  rw [error,z,ite_eq_left rfl,zero_smul,sub_zero]
  rfl

lemma error_eq (s : Bool) (t : ℝ) :
    error b s t = valid.approx s t + chart.changeV b.lines.isUpper s t := by
  have hv := (verified s).graph b t
  have hx := verifiedX.graph b t
  have hy := verifiedY.graph b t
  have hh := ((hv.2.1.add (hv.2.2.smul (chart.freq t-1))).sub
    ((hx.mul hv).smul (d s))).sub ((hy.mul hy).smul (z s t))
  have hr := (valid.rep s t).add (placed (chart.diff_cont b.lines.isUpper s t))
  refine hh.eq ?_
  convert hr using 1
  · rfl
  ext p
  have hm := (verified s).modes t
  simp only [A,lap,Data.w,K,hm.xx_phys,hm.yy_phys,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,
    Pi.neg_apply,Pi.smul_apply,smul_eq_mul,physical_apply,liftLine,Data.residual,Data.diff,
    offset,one_mul]
  split
  · rw [mul_div_cancel₀ _ (by norm_num : (9:ℝ) ≠ 0)]
    ring
  ring

lemma error_bound (s : Bool) (ht : t ∈ seg) : ‖error b s t‖ ≤ 3/10^6 := by
  rw [error_eq]
  exact (norm_add_le ..).trans ((add_le_add (valid.approx_le s ht)
    (Data.change_le (verified s) b.lines.isUpper ht)).trans (by norm_num))

lemma error_lip (s : Bool) (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖error b s t - error b s u‖ ≤ 1/10^4*|t-u| := by
  rw [error_eq,error_eq,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (valid.approx_lip s ht hu)
    (Data.change_lip (verified s) b.lines.isUpper ht hu)).trans
      (by linarith only [abs_nonneg (t-u)]))

end Tangential.Certificate.Chart
