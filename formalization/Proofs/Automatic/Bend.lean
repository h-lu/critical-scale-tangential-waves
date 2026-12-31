module
public import Proofs.Automatic.OuterScale

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- A quadratic conformal change with positive first component on the
lateral edges. Only the local derivatives and the image are needed. -/
def bend (z : Pt) : Pt := (z.1-z.1^2/16+z.2^2/16,z.2-z.1*z.2/8)
def i : Field := fun z => 1-z.1/8
def j : Field := fun z => z.2/8
def weight : Field := i*i+j*j
def level : Field := fun z => 1+(bend z).1

lemma bend_zero : bend 0 = 0 := by simp [bend]
lemma bend_reg : ContDiff ℝ ∞ bend := by unfold bend;fun_prop
lemma i_reg : ContDiff ℝ ∞ i := by unfold i;fun_prop
lemma j_reg : ContDiff ℝ ∞ j := by unfold j;fun_prop
lemma weight_reg : ContDiff ℝ ∞ weight := (i_reg.mul i_reg).add (j_reg.mul j_reg)
lemma level_reg : ContDiff ℝ ∞ level := contDiff_const.add bend_reg.fst

lemma bend_x (z : Pt) : HasDerivAt (fun t => bend (t,z.2)) (i z,-j z) z.1 := by
  have ht := hasDerivAt_id' z.1
  have hx := (ht.fun_sub ((ht.pow 2).div_const 16)).add_const (z.2^2/16)
  have hy := ((ht.mul_const z.2).div_const 8).const_sub z.2
  convert! hx.prodMk hy using 1
  unfold i j
  ext <;> dsimp <;> ring

lemma bend_y (z : Pt) : HasDerivAt (fun t => bend (z.1,t)) (j z,i z) z.2 := by
  have ht := hasDerivAt_id' z.2
  have hx := ((ht.pow 2).div_const 16).const_add (z.1-z.1^2/16)
  have hy := ht.fun_sub ((ht.const_mul z.1).div_const 8)
  convert! hx.prodMk hy using 1
  unfold i j
  ext <;> dsimp <;> ring

variable {f : Field}

lemma dx_bend (hf : Differentiable ℝ f) :
    dx (f ∘ bend) = (dx f ∘ bend)*i - (dy f ∘ bend)*j := by
  funext z
  have he := ((hf (bend z)).hasFDerivAt.comp_hasDerivAt z.1 (bend_x z)).deriv
  rw [gradient_apply (hf _)] at he
  exact he.trans (by simp [dot2,grad,sub_eq_add_neg])

lemma dy_bend (hf : Differentiable ℝ f) :
    dy (f ∘ bend) = (dx f ∘ bend)*j + (dy f ∘ bend)*i := by
  funext z
  have he := ((hf (bend z)).hasFDerivAt.comp_hasDerivAt z.2 (bend_y z)).deriv
  rw [gradient_apply (hf _)] at he
  exact he

lemma i_x (z : Pt) : dx i z = -(1/8) := by
  exact (((hasDerivAt_id' z.1).div_const 8).const_sub 1).deriv
lemma i_y (z : Pt) : dy i z = 0 := (hasDerivAt_const z.2 (1-z.1/8)).deriv
lemma j_x (z : Pt) : dx j z = 0 := (hasDerivAt_const z.1 (z.2/8)).deriv
lemma j_y (z : Pt) : dy j z = 1/8 := ((hasDerivAt_id' z.2).div_const 8).deriv

lemma level_x (z : Pt) : dx level z = i z := by
  have ht := hasDerivAt_id' z.1
  have hx := ((ht.fun_sub ((ht.pow 2).div_const 16)).add_const (z.2^2/16)).const_add 1
  exact hx.deriv.trans (by unfold i;ring)

lemma weight_x (z : Pt) : dx weight z = -i z/4 := by
  have hi := i_reg.differentiable (by simp)
  have hj := j_reg.differentiable (by simp)
  simp only [weight,dx_add (hi.mul hi) (hj.mul hj),dx_mul hi hi,dx_mul hj hj,Pi.mul_apply,
    Pi.add_apply,i_x,j_x]
  ring

lemma lap_bend (hf : ContDiff ℝ 2 f) (z : Pt) :
    lap (f ∘ bend) z = weight z * lap f (bend z) := by
  have hd := hf.differentiable (by simp)
  have hb := bend_reg.differentiable (by simp)
  have hx := (diff_dx hf).comp hb
  have hy := (diff_dy hf).comp hb
  have hi := i_reg.differentiable (by simp)
  have hj := j_reg.differentiable (by simp)
  rw [lap,dx_bend hd,dy_bend hd,dx_sub (hx.mul hi) (hy.mul hj),dy_add (hx.mul hj) (hy.mul hi),
    dx_mul hx hi,dx_mul hy hj,dy_mul hx hj,dy_mul hy hi,
    dx_bend (diff_dx hf),dx_bend (diff_dy hf),dy_bend (diff_dx hf),dy_bend (diff_dy hf)]
  simp only [lap,weight,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,i_x,j_x,i_y,j_y]
  ring

end Tangential.Wall.Automatic
