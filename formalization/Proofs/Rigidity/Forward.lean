module
public import Proofs.Rigidity.Section

/-! One-sided comparison for a bounded solution of the difference PDE. -/
@[expose] public noncomputable section
namespace Tangential.Data
open Filter Set Rates
open scoped Topology

def forward (D : Field) : Line := fun z =>
  dot (row (dy D) z) (row D z) + observe (dy D) z ^ 2 / (2*κCone)
def speed (D : Field) : Line := fun z =>
  norm2 (row (dy D) z) + dot (row (dy (dy D)) z) (row D z) +
    observe (dy D) z * observe (dy (dy D)) z / κCone

variable {D w u : Field} {c : Cells} {x : ℝ}
lemma forward_deriv (h : Reg 0 2 D) (z : ℝ) :
    HasDerivAt (forward D) (speed D z) z := by
  convert (dot_deriv h z).add (((observe_deriv (D := dy D) h.2.2 z).fun_pow 2).div_const
    (2*κCone)) using 1
  · rfl
  simp only [speed,Nat.cast_ofNat,Nat.reduceSub,pow_one,κCone]
  ring

lemma forward_bdd (h : Reg 0 2 D) : ∃ C : ℝ, ∀ z, forward D z ≤ C := by
  have h0 : Control 0 D := Control.of_higher h
  have h1 : Control 0 (dy D) := Control.of_higher (n := 1) h.2.2
  obtain ⟨C,hC⟩ := (h1.mul h0).growth
  obtain ⟨A,hA⟩ := (h1.mul h1).growth
  simp only [zero_add,zero_mul,Real.exp_zero,mul_one] at hC hA
  refine ⟨C+A/(2*κCone),fun z => add_le_add (hC z)
    (div_le_div_of_nonneg_right (((h1.slice z).proj_le).trans ?_) (by unfold κCone; positivity))⟩
  simpa only [sectionInt,Pi.mul_apply,norm2,row,sq] using hA z

lemma forward_nonpos {f g : Line} (h : ∀ z, HasDerivAt f (g z) z)
    (hb : ∃ C : ℝ, ∀ z, f z ≤ C) (hp : ∀ z, x ≤ z → f z/2 ≤ g z) :
    f x ≤ 0 := by
  have hd := rescale_deriv h (1/2)
  have hm : MonotoneOn (rescale f (1/2)) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (continuous_iff_continuousAt.mpr
      fun z => (hd z).continuousAt).continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    rw [(hd z).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [hp z (interior_subset hz)])
  obtain ⟨C,hC⟩ := hb
  have hl : Tendsto (fun z : ℝ => Real.exp (-(1/2)*z)*C) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,zero_mul] using (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (show -(1/2:ℝ)<0 by norm_num)).mpr tendsto_id)).mul_const C
  have ht : rescale f (1/2) x ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop x] with z hz
    exact (hm le_rfl hz hz).trans (mul_le_mul_of_nonneg_left (hC z) (Real.exp_pos _).le)
  exact nonpos_of_mul_nonpos_right ht (Real.exp_pos _)

lemma forward_zero {f g : Line} (h : ∀ z, HasDerivAt f (g z) z)
    (hb : ∃ C : ℝ, ∀ z, f z ≤ C) (hp : ∀ z, x ≤ z → f z/2 ≤ g z)
    (hx : 0 ≤ f x) : g x ≤ 0 := by
  by_contra! he
  obtain ⟨z,hz,hz'⟩ := ((deriv_neg_right (h x).neg (neg_neg_of_pos he)).and
    (eventually_mem_nhdsWithin (a := x) (s := Ioi x))).exists
  have ht := forward_nonpos (x := z) h hb (fun y hy => hp y ((mem_Ioi.mp hz').le.trans hy))
  exact hz.not_ge (neg_le_neg (ht.trans hx))

end Tangential.Data

