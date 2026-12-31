module
public import Proofs.Certificate.Trig

/-! The integral validated by the upper-profile witness. All estimates
here refer to x = s/9. The constant Q approximates D π² / 81. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real

lemma D_cast : (D:ℝ) = 10^18 := by norm_num [D]
lemma M_cast : (M:ℝ) = 10^31 := by norm_num [M]
lemma Q_err : |π^2/81 - (Q:ℝ)/D| ≤ 1/10^18 := by
  rw [D_cast,abs_le]
  norm_num [Q]
  constructor <;> linarith only [(abs_le.mp pi_square).1,(abs_le.mp pi_square).2]

lemma avg_line {f : Line} (hf : Continuous f) :
    avg (fun p => f p.1) = ∫ x in (0:ℝ)..1, f x := by
  rw [avg_prod (f:=fun p => f p.1) (hf.comp continuous_fst)]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
  exact mul_div_cancel_left₀ _ (by unfold tau; positivity)

namespace Upper

def val (x : ℝ) := 9/2*(1+x^2) + 4*line (unit 0) 0 32 rowData (π*x)/D
def mat (x : ℝ) := 4*line (normal 0) 0 32 rowData (π*x)/D
def R (x : ℝ) := (Q:ℝ)/D * mat x - 1/9 + val x^2 - 81*x^2

lemma eq₀ (p : Pt) : eval 32 data unit p = 4*line (unit 0) 0 32 rowData (π*p.1) :=
  eval_one ..
lemma eq₂ (p : Pt) : eval 32 data normal p = 4*line (normal 0) 0 32 rowData (π*p.1) :=
  eval_one ..

lemma cont_R : Continuous R := by
  have h₁ := (line_smooth (unit 0) 0 32 rowData).continuous
  have h₂ := (line_smooth (normal 0) 0 32 rowData).continuous
  unfold R val mat
  fun_prop

lemma lower (x : ℝ) : 4/5 ≤ val x := by
  have hb : |eval 32 data unit (x,0)| ≤ (3700000000000000000:ℝ) :=
    (eval_bound ..).trans (by exact_mod_cast weight₀)
  rw [eq₀] at hb
  unfold val
  rw [D_cast]
  linarith only [(abs_le.mp hb).1,sq_nonneg x]

lemma mat_bound (x : ℝ) : |mat x| ≤ 6 := by
  have hb : |eval 32 data normal (x,0)| ≤ (6000000000000000000:ℝ) :=
    (eval_bound ..).trans (by exact_mod_cast weight₂)
  rw [eq₂] at hb
  unfold mat
  rw [D_cast,abs_div,abs_of_pos (by positivity : (0:ℝ) < 10^18),div_le_iff₀ (by positivity)]
  exact hb.trans (by norm_num)

set_option maxHeartbeats 800000 in
theorem R_sq : (∫ x in (0:ℝ)..1, R x^2) ≤ 1 / (200000000:ℝ)^2 := by
  have ea := (eval_enc 400 257 32 0 data unit (by decide)).add
    (Enc.const 400 257 32 32 (9*D/2))
  have eb := eval_enc 400 257 32 0 data normal (by decide)
  have ec := Enc.const 400 257 32 32 (9*D/2)
  have e₀ := (((ea.mul ea).times 9).add ((eb.pad 32 32).times (9*Q))).add
    (Enc.const 400 257 64 64 (-D^2))
  have e₁ := ((ea.mul ec).times 18).add (Enc.const 400 257 64 64 (-729*D^2))
  have e₂ := (ec.mul ec).times 9
  have h := Triple.sound (x:=defect) (n:=64) (m:=64) e₀ e₁ e₂ admissible
  let A : Field := eval 32 data unit + fun _ => ((9*D/2:ℤ):ℝ)
  let B : Field := fun _ => ((9*D/2:ℤ):ℝ)
  let K := eval 32 data normal
  let X := ((9:ℤ):ℝ) • (A*A) + ((9*Q:ℤ):ℝ) • K + fun _ => ((-D^2:ℤ):ℝ)
  let Y := ((18:ℤ):ℝ) • (A*B) + fun _ => ((-729*D^2:ℤ):ℝ)
  let Z := ((9:ℤ):ℝ) • (B*B)
  change (M:ℝ)*avg (fun p => (X p + p.1^2*Y p + p.1^4*Z p)^2) ≤ limit at h
  have he : (fun p : Pt => (X p + p.1^2*Y p + p.1^4*Z p)^2) =
      fun p => (9*(D:ℝ)^2)^2 * (R p.1)^2 := by
    ext p
    rw [← mul_pow]
    congr 1
    simp only [X,Y,Z,A,B,K,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
      eq₀,eq₂,R,val,mat]
    norm_num [D]
    ring
  rw [he,avg_const,avg_line (f:=fun x => R x^2) (cont_R.pow _),M_cast,D_cast] at h
  norm_num [limit,M,D] at h
  linarith only [h]

end Upper
end Tangential.Certificate
