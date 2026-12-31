module
public import Proofs.Automatic.Bend

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def box : Set Pt := Icc (-(1/4)) (1/4) ×ˢ Icc (-2) 2
def innerBox : Set Pt := Icc (-(1/8)) (1/8) ×ˢ Icc (-(3/2)) (3/2)
def source : Field := weight * (level*level)

lemma box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
lemma inner_compact : IsCompact innerBox := isCompact_Icc.prod isCompact_Icc
lemma source_reg : ContDiff ℝ ∞ source := weight_reg.mul (level_reg.mul level_reg)

variable {z : Pt}

lemma level_bound (hz : z ∈ box) : 1/2 ≤ level z ∧ level z ≤ 2 := by
  rcases hz with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  change -(1/4) ≤ z.1 at h₁
  change z.1 ≤ 1/4 at h₂
  simp only [level,bend]
  constructor <;> nlinarith [sq_nonneg z.1,sq_nonneg z.2]

lemma i_bound (hz : z ∈ box) : 31/32 ≤ i z ∧ i z ≤ 33/32 := by
  unfold i
  constructor <;> linarith only [hz.1.1,hz.1.2]

lemma weight_val (z : Pt) : weight z = i z^2+j z^2 := by simp [weight,sq]
lemma weight_bound (hz : z ∈ box) : 7/8 ≤ weight z ∧ weight z ≤ 2 := by
  have h := i_bound hz
  have hj : j z^2 ≤ (1/4:ℝ)^2 := by unfold j;nlinarith only [hz.2.1,hz.2.2]
  rw [weight_val]
  constructor <;> nlinarith [sq_nonneg (j z)]

lemma weight_slope (hz : z ∈ box) : -(1/3) ≤ dx weight z ∧ dx weight z ≤ 0 := by
  rw [weight_x]
  constructor <;> linarith [i_bound hz]

lemma source_x (z : Pt) : dx source z =
    (dx weight z * level z + 2*weight z*i z)*level z := by
  have hw := weight_reg.differentiable (by simp)
  have hl := level_reg.differentiable (by simp)
  simp only [source,dx_mul hw (hl.mul hl),dx_mul hl hl,Pi.mul_apply,Pi.add_apply,level_x]
  ring

lemma source_slope (hz : z ∈ box) : 1/4 < dx source z := by
  obtain ⟨hl,hL⟩ := level_bound hz
  have hp : 0 < level z := by linarith
  have hw := mul_le_mul (weight_bound hz).1 (i_bound hz).1
    (by norm_num) (by linarith [(weight_bound hz).1])
  have ha := mul_le_mul_of_nonneg_right (weight_slope hz).1 hp.le
  have he : 1 ≤ dx weight z * level z + 2*weight z*i z := by linarith only [hw,ha,hL]
  rw [source_x]
  linarith only [hl,mul_le_mul_of_nonneg_right he hp.le]

lemma inner_in (hz : z ∈ innerBox) : box ∈ 𝓝 z := by
  have hx : z.1 ∈ Ioo (-(1/4)) (1/4) := by
    constructor <;> linarith only [hz.1.1,hz.1.2]
  have hy : z.2 ∈ Ioo (-2) 2 := by constructor <;> linarith only [hz.2.1,hz.2.2]
  exact prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Icc_mem_nhds hy.1 hy.2)

lemma inner_sub : innerBox ⊆ box := fun _ hz => mem_of_mem_nhds (inner_in hz)

lemma level_lap (z : Pt) : lap level z = 0 := by
  have hx : dx level = i := funext level_x
  have hy : dy level = j := by
    funext y
    have ht := hasDerivAt_id' y.2
    have hu := (((ht.pow 2).div_const 16).const_add (y.1-y.1^2/16)).const_add 1
    exact hu.deriv.trans (by unfold j;ring)
  rw [lap,hx,hy,Pi.add_apply,i_x,j_y,neg_add_cancel]

end Tangential.Wall.Automatic
