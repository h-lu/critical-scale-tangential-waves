module
public import Proofs.Small.Solve

/-! Quadratic remainder in the graph norm. The same estimate
controls the self-map and its Lipschitz constant. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
variable {c : Cells} (b : Frame c tau) {t u : ℝ} {x y : Triple}

def bil (t : ℝ) (x y : Triple) : Triple :=
  (-b.prod x.1 y.1 - t • b.prod x.2.1 y.2.1 + x.2.2 • b.angularOp y.1,
   (-2:ℝ) • b.prod x.1 y.2.1 + x.2.2 • b.angularOp y.2.1,0)

lemma bil_sub (t : ℝ) (x y : Triple) :
    nonlin b t x - nonlin b t y = bil b t (x-y) x + bil b t y (x-y) := by
  simp only [nonlin,bil,Prod.fst_sub,Prod.snd_sub,map_sub,sub_apply,smul_sub,
    sub_smul,Prod.mk_sub_mk,Prod.mk_add_mk,sub_zero,add_zero]
  congr 2 <;> abel

lemma bil_bound (ht : t ∈ seg) (x y : Triple) : ‖bil b t x y‖ ≤ 7*‖x‖*‖y‖ := by
  obtain ⟨hu,hv,hz⟩ := tri_norm x
  obtain ⟨hu',hv',_⟩ := tri_norm y
  have hp {a d : Space} (ha : ‖a‖ ≤ ‖x‖) (hd : ‖d‖ ≤ ‖y‖) :
      ‖b.prod a d‖ ≤ 3*‖x‖*‖y‖ :=
    (prod3 b a d).trans (mul_le_mul (by gcongr) hd (by positivity) (by positivity))
  have hk {a : Space} (ha : ‖a‖ ≤ ‖y‖) :
      ‖x.2.2 • b.angularOp a‖ ≤ ‖x‖*‖y‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hz ((K_norm b a).trans ha) (norm_nonneg _) (norm_nonneg _)
  refine tri_le.mpr ⟨?_,?_,by simp only [bil,abs_zero]; positivity⟩
  · refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (hk hu')).trans ?_)
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    have hh := mul_le_of_le_one_left (norm_nonneg (b.prod x.2.1 y.2.1))
      (show t ≤ 1 by linarith only [ht.2])
    linarith only [hp hu hu',hp hv hv',hh]
  refine (norm_add_le ..).trans ((add_le_add le_rfl (hk hv')).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hp hu hv']

def rad : ℝ := 1/10^4
lemma rad_pos : 0 < rad := by norm_num [rad]

lemma rhs_bound (ht : t ∈ seg) (hx : ‖x‖ ≤ rad) : 20*‖rhs b t x‖ ≤ rad := by
  have hh : ‖nonlin b t x‖ ≤ 7*‖x‖*‖x‖ := bil_bound b ht x x
  rw [rhs,norm_neg]
  have hl := (norm_add_le ..).trans (add_le_add (base_le b t ht) hh)
  unfold rad at *
  linarith only [hl,pow_le_pow_left₀ (norm_nonneg _) hx 2]

lemma rhs_lip (ht : t ∈ seg) (hx : ‖x‖ ≤ rad) (hy : ‖y‖ ≤ rad) :
    ‖rhs b t x-rhs b t y‖ ≤ 14*rad*‖x-y‖ := by
  rw [rhs,rhs,neg_sub_neg,norm_sub_rev,add_sub_add_left_eq_sub,bil_sub]
  have hh := (norm_add_le ..).trans (add_le_add (bil_bound b ht (x-y) x)
    (bil_bound b ht y (x-y)))
  linarith only [hh,mul_le_mul_of_nonneg_right hx (norm_nonneg (x-y)),
    mul_le_mul_of_nonneg_right hy (norm_nonneg (x-y))]

lemma rhs_var (ht : t ∈ seg) (hu : u ∈ seg) (hx : ‖x‖ ≤ rad) :
    ‖rhs b t x-rhs b u x‖ ≤ 2/10^4 * |t-u| := by
  rw [rhs,rhs,neg_sub_neg,norm_sub_rev,add_sub_add_comm]
  have he : nonlin b t x - nonlin b u x = ((u-t) • b.prod x.2.1 x.2.1,0,0) := by
    simp only [nonlin,Prod.mk_sub_mk,sub_smul,sub_self]
    congr 1
    abel
  have hm : ‖b.prod x.2.1 x.2.1‖ ≤ 3*rad*rad :=
    (prod3 b _ _).trans (by have := (tri_norm x).2.1.trans hx; have := rad_pos; gcongr)
  refine (norm_add_le ..).trans ((add_le_add (base_lip b t ht hu) le_rfl).trans ?_)
  rw [he,Prod.norm_def,Prod.norm_def,norm_zero,norm_zero,max_self,
    max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_sub_comm u]
  unfold rad at hm
  linarith only [mul_le_mul_of_nonneg_left hm (abs_nonneg (t-u)),abs_nonneg (t-u)]

end Tangential.Small
