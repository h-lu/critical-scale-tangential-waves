module
public import Proofs.Small.Frequency

/-! Recombination of the even and odd harmonics into the actual
equation at the corrected frequency. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart Real
variable {c : Cells} (b : Frame c tau) {t : ℝ}

def evenPart (t : ℝ) := X b t + (sol b t).1
def oddPart (t : ℝ) := Y b t + (sol b t).2.1
def waveVec (t : ℝ) := evenPart b t + √t • oddPart b t
def angular (t : ℝ) := b.B (waveVec b t)
def field (t : ℝ) := stretch (k b t) (angular b t)

lemma even_mem (ht : t ∈ seg) : evenPart b t ∈ sector b 1 :=
  (sector b 1).add_mem (X_mem b t) (mem_good.mp (solution b ht).mem).1
lemma odd_mem (ht : t ∈ seg) : oddPart b t ∈ sector b (-1) :=
  (sector b (-1)).add_mem (Y_mem b t) (mem_good.mp (solution b ht).mem).2

lemma even_eq (ht : t ∈ seg) :
    mainOp b (rate b t) (evenPart b t) - b.prod (evenPart b t) (evenPart b t) -
      t • b.prod (oddPart b t) (oddPart b t) = 0 := by
  have he : lin₁ b t (sol b t) = -(error b false t + (nonlin b t (sol b t)).1) :=
    congrArg Prod.fst (solution b ht).eqn
  rw [errorX] at he
  rw [← sub_eq_zero.mpr he]
  simp only [evenPart,oddPart,rate,lin₁,nonlin,curP,P_apply,main_apply,map_add,add_apply,
    b.prod_comm (sol b t).1 (X b t),b.prod_comm (sol b t).2.1 (Y b t)]
  module

lemma odd_eq (ht : t ∈ seg) :
    mainOp b (rate b t) (oddPart b t) - (2:ℝ) • b.prod (evenPart b t) (oddPart b t) = 0 := by
  have he : lin₂ b t (sol b t) = -(error b true t + (nonlin b t (sol b t)).2.1) :=
    congrArg (fun x : Triple => x.2.1) (solution b ht).eqn
  rw [errorY] at he
  rw [← sub_eq_zero.mpr he]
  simp only [evenPart,oddPart,rate,lin₂,nonlin,curP,P_apply,main_apply,map_add,add_apply,
    b.prod_comm (sol b t).1 (Y b t)]
  module

lemma equation (ht : t ∈ seg) : b.equationMap (k b t) (waveVec b t) = 0 := by
  have he := even_eq b ht
  have ho := odd_eq b ht
  rw [sub_eq_zero] at he ho
  rw [Frame.equationMap,Frame.principal_apply,k_sq b ht,← main_apply,waveVec,map_add,map_smul,
    map_add b.prod,map_smul b.prod,add_apply,_root_.smul_apply,map_add,map_add,
    map_smul,map_smul,smul_add,smul_smul,← sq,sq_sqrt ht.1,
    b.prod_comm (oddPart b t) (evenPart b t),ho]
  rw [sub_eq_iff_eq_add.mp he]
  module

lemma angular_eq (t : ℝ) : angular b t = b.B (evenPart b t) + √t • b.B (oddPart b t) := by
  rw [angular,waveVec,map_add,map_smul]

lemma close_odd (ht : t ∈ seg) : ‖b.B (oddPart b t)-b.B (G b)‖ ≤ 2/100 := by
  have hh : ‖b.B (Y b t)-b.B (G b)‖ ≤ 1/100 := verifiedY.B_move b ht
  have hv := (tri_le.mp (solution b ht).bound).2.1
  unfold rad at hv
  rw [oddPart,map_add,add_sub_right_comm]
  exact (norm_add_le ..).trans ((add_le_add hh (sup3 b _)).trans (by linarith only [hv]))

lemma positive_odd (ht : t ∈ seg) : 9/10 < b.B (oddPart b t) (0,0) := by
  have hh := (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 2/100)).mp
    (close_odd b ht) (0,0)
  have he : b.B (G b) (0,0) = chart.w true 0 (0,0) := verifiedY.point b 0 _
  rw [Real.norm_eq_abs,sub_apply,he] at hh
  linarith only [(abs_le.mp hh).1,G_positive]

lemma angular_shift (ht : t ∈ seg) : shift (angular b t) π =
    (b.B (evenPart b t):Field) - √t • (b.B (oddPart b t):Field) := by
  have ha : Grade 1 (b.B (evenPart b t)) := even_mem b ht
  have hb : Grade (-1) (b.B (oddPart b t)) := odd_mem b ht
  rw [angular_eq]
  change shift (b.B (evenPart b t)) π + √t • shift (b.B (oddPart b t)) π = _
  rw [ha.half,hb.half,one_smul,neg_one_smul,smul_neg,sub_eq_add_neg]

lemma angular_order (ht : t ∈ seg) (hp : 0 < t) :
    angular b t (0,π) < angular b t (0,0) := by
  have he := congrFun (angular_shift b ht) (0,0)
  have hh := mul_pos (sqrt_pos.mpr hp) (show 0 < b.B (oddPart b t) (0,0) by
    linarith only [positive_odd b ht])
  simp only [shift,zero_add,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [he,angular_eq,add_apply,_root_.smul_apply,smul_eq_mul]
  linarith only [hh]

end Tangential.Small
