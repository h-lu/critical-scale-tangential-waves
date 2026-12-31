module
public import Proofs.Cubic.Well

/-! Two exact comparison solutions with Neumann data at zero.
Only their signs and decay are needed for the Sturm argument. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Filter
open scoped Topology

def sechB (c : Cells) (s : ℝ) := (Real.cosh (c.rateB*s))⁻¹
def testGround (c : Cells) (s : ℝ) := c.sechB s ^ 3
def testNode (c : Cells) (s : ℝ) := c.sechB s * (5*c.th s^2-1)

structure TestLevel (c : Cells) (k : ℝ) (u : Line) : Prop where
  du : ∀ s, HasDerivAt u (deriv u s) s
  dd : ∀ s, HasDerivAt (deriv u) ((2*c.well s-k)*u s) s
  center : deriv u 0 = 0
  vanish : Tendsto u atTop (𝓝 0) ∧ Tendsto (deriv u) atTop (𝓝 0)

lemma sechB_pos (c : Cells) (s : ℝ) : 0 < c.sechB s := inv_pos.mpr (Real.cosh_pos _)
lemma sechB_der (c : Cells) (s : ℝ) :
    HasDerivAt c.sechB (-c.rateB*c.th s*c.sechB s) s := by
  have h := (Real.hasDerivAt_cosh _).comp s ((hasDerivAt_id' s).const_mul c.rateB)
  convert h.inv (Real.cosh_pos _).ne' using 1
  · rfl
  simp only [sechB,th,Real.tanh_eq_sinh_div_cosh,Function.comp_apply,mul_one]
  ring

lemma testGround_der (c : Cells) (s : ℝ) :
    HasDerivAt c.testGround (-3*c.rateB*c.th s*c.testGround s) s := by
  convert (c.sechB_der s).pow 3 using 1
  · rfl
  unfold testGround
  norm_num; ring

lemma testNode_der (c : Cells) (s : ℝ) :
    HasDerivAt c.testNode (c.rateB*c.sechB s*(11*c.th s-15*c.th s^3)) s := by
  convert (c.sechB_der s).mul ((((Lines.th_der c s).pow 2).const_mul 5).sub_const 1) using 1
  · rfl
  norm_num; ring

namespace Lines
variable {c : Cells} (hc : c.Lines)
include hc

lemma th_lim : Tendsto c.th atTop (𝓝 1) :=
  Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const hc.rateB_pos |>.congr'
    (.of_forall fun _ => mul_comm ..))
lemma sechB_lim : Tendsto c.sechB atTop (𝓝 0) :=
  (Real.tendsto_cosh_atTop.comp (tendsto_id.atTop_mul_const hc.rateB_pos |>.congr'
    (.of_forall fun _ => mul_comm ..))).inv_tendsto_atTop

lemma ground_test : TestLevel c (-5*c.rateB^2) c.testGround := by
  have hd := c.testGround_der
  have he : deriv c.testGround = fun s => -3*c.rateB*c.th s*c.testGround s :=
    funext fun s => (hd s).deriv
  have hh : Tendsto c.testGround atTop (𝓝 0) := by
    simpa [testGround] using! hc.sechB_lim.pow 3
  refine ⟨fun s => (hd s).differentiableAt.hasDerivAt,fun s => ?_,?_,hh,?_⟩
  · rw [he]
    convert ((th_der c s).const_mul (-3*c.rateB)).mul (hd s) using 1
    have hb : c.depth = 2*c.rateB^2 := by linarith [hc.rateB_sq]
    simp only [well,hb]
    ring
  · rw [he]; simp [th]
  · rw [he]; simpa using (hc.th_lim.const_mul (-3*c.rateB)).mul hh

lemma node_test : TestLevel c (3*c.rateB^2) c.testNode := by
  have hd := c.testNode_der
  have he : deriv c.testNode = fun s => c.rateB*c.sechB s*(11*c.th s-15*c.th s^3) :=
    funext fun s => (hd s).deriv
  refine ⟨fun s => (hd s).differentiableAt.hasDerivAt,fun s => ?_,?_,?_,?_⟩
  · rw [he]
    have h := th_der c s
    convert ((c.sechB_der s).const_mul c.rateB).mul
      ((h.const_mul 11).sub ((h.pow 3).const_mul 15)) using 1
    have hb : c.depth = 2*c.rateB^2 := by linarith [hc.rateB_sq]
    simp only [well,testNode,hb]
    norm_num; ring
  · rw [he]; simp [th]
  · simpa [testNode] using! hc.sechB_lim.mul (((hc.th_lim.pow 2).const_mul 5).sub_const 1)
  · rw [he]
    simpa using (hc.sechB_lim.const_mul c.rateB).mul
      ((hc.th_lim.const_mul 11).sub ((hc.th_lim.pow 3).const_mul 15))

lemma node_sign {s t : ℝ} (hs : 0 ≤ s) (h : s < t) :
    0 ≤ c.testNode s → 0 < c.testNode t := by
  intro hz
  have hu := nonneg_of_mul_nonneg_right hz (c.sechB_pos s)
  have hv : c.th s < c.th t := Real.tanh_strictMono (mul_lt_mul_of_pos_left h hc.rateB_pos)
  have hn : 0 ≤ c.th s := Real.tanh_nonneg (mul_nonneg hc.rateB_pos.le hs)
  exact mul_pos (c.sechB_pos t) (by linarith only [hu,pow_lt_pow_left₀ hv hn (by decide : 2 ≠ 0)])

end Lines
end Tangential.Cells

