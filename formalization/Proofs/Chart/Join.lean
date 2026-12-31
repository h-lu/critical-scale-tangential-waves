module
public import Proofs.Chart.Start
public import Proofs.Traces.Chain

/-! Comparison at 0.194 with the first regular trial at frequency
1.62. The two different normal truncations use the same basis. -/
public noncomputable section
namespace Tangential.Certificate.Chart
open Finset Real Galerkin

private lemma scale47 (i : ℕ) (hi : i < 7) :
    (47:ℝ)^i*50^(6-i) = 50^6*(47/50:ℝ)^i := by
  rw [div_pow,mul_div_assoc',eq_div_iff (by positivity : (50:ℝ)^i ≠ 0),mul_assoc,
    ← pow_add,Nat.sub_add_cancel (by omega),mul_comm]

lemma at47_eq (v : Data) {s : Bool} (h : v.Checked s) (x : Pt) :
    synth 51 13 unit (at47 v s) x = 50^6*(D:ℝ)*v.W s unit (194/1000) x := by
  rw [Data.W,predict,show r (194/1000) = 47/50 by norm_num [r],mul_assoc,
    mul_div_cancel₀ _ (by rw [D_cast]; positivity)]
  have he (i : ℕ) := eval_eq 51 (l:=(v.u s)[i]?.getD []) (n:=13) (h.shape.2 i) unit x
  simp only [poly,he,synth,at47,combine,total_eq,h.dim]
  push_cast
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k hk => ?_
  rw [scale47 k (mem_range.mp hk)]
  ring

lemma edge_eq (x : Pt) : synth 51 13 unit extend0 x = (D:ℝ)*p00.W unit (-1) x := by
  have h := p00.legal.endpoint_eq (n:=13) (by decide) unit (-1) x
  rw [Int.cast_neg,Int.cast_one] at h
  rw [h,mul_div_cancel₀ _ (by rw [D_cast]; positivity),synth,synth]
  refine sum_congr rfl fun j _ => ?_
  have he : range 39 ⊆ range 51 := range_mono (by decide)
  refine (sum_subset he (f:=fun i => (unit j i:ℝ)*basis x i j*extend0 i j) ?_).symm.trans ?_
  · intro i _ hi
    simp [extend0,mt mem_range.mpr hi]
  exact sum_congr rfl fun i hi => by rw [extend0,ite_eq_left (mem_range.mp hi)]

lemma synth_diff (x : Pt) : synth 51 13 unit (gapCoeff chart) x =
    25*synth 51 13 unit (at47 chart false) x + 11*synth 51 13 unit (at47 chart true) x -
      25*50^6*synth 51 13 unit extend0 x := by
  simp only [synth,gapCoeff]
  push_cast
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma join_eval (x : Pt) :
    |chart.W false unit (194/1000) x + 44/100 * chart.W true unit (194/1000) x -
      p00.W unit (-1) x| ≤ 2/1000 := by
  have hh := joined
  rw [connection,decide_eq_true_eq] at hh
  rify at hh
  have he := synth_bound (m:=51) (n:=13) (gapCoeff chart) x
  rw [synth_diff,at47_eq chart verifiedX,at47_eq chart verifiedY,edge_eq,D_cast] at he
  rw [D_cast] at hh
  rw [abs_le]
  constructor <;> linarith only [hh,(abs_le.mp he).1,(abs_le.mp he).2]

lemma join_bound {c : Cells} (b : Frame c tau) :
    ‖b.B (X b (194/1000)) + (44/100:ℝ) • b.B (Y b (194/1000)) -
      p00.legal.curve (-1)‖ ≤ 2/1000 := by
  refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr ?_
  intro p
  simp only [Real.norm_eq_abs,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,X,Y,verifiedX.point,verifiedY.point,congrFun (p00.legal.curve_eq (-1)) p,
    Data.w,physical_apply,one_mul,seed_apply]
  split
  · exact join_eval _
  norm_num

end Tangential.Certificate.Chart
