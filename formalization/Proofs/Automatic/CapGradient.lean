module
public import Proofs.Automatic.Cap

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {z y : Pt} {ε K δ : ℝ} {v F : Field}

lemma inner_shift (hz : z ∈ innerBox)
    (hx : |y.1-z.1| ≤ 1/8) (hy : |y.2-z.2| ≤ 1/8) : y ∈ box := by
  rcases abs_le.mp hx with ⟨hx,hx'⟩
  rcases abs_le.mp hy with ⟨hy,hy'⟩
  exact ⟨⟨by linarith only [hz.1.1,hx], by linarith only [hz.1.2,hx']⟩,
    by linarith only [hz.2.1,hy], by linarith only [hz.2.2,hy']⟩

lemma level_y (z : Pt) : dy level z = j z := by
  have ht := hasDerivAt_id' z.2
  have hu := (((ht.pow 2).div_const 16).const_add (z.1-z.1^2/16)).const_add 1
  exact hu.deriv.trans (by unfold j;ring)

def cost (K : ℝ) := 2*K+(2*K^2+9)+1

namespace Cap
variable (b : Cap K δ ε v F)
include b

lemma pos : 0 < K := one_pos.trans_le b.kp
lemma scaled (hz : z ∈ box) : |ε^2 * lap v z| ≤ 2*K^2+9 := by
  have hl := level_bound hz
  have hw := weight_bound hz
  have hs : |source z| ≤ 8 := by
    rw [source,Pi.mul_apply,Pi.mul_apply,← sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ weight z),
      abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul hw.2 (pow_le_pow_left₀ (by linarith) hl.2 2) (sq_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hF : |F z| ≤ 9 := by
    linarith only [hs,(abs_sub_abs_le_abs_sub _ _).trans (b.approx _ hz),b.du]
  have he := b.pde _ hz
  rw [neg_mul] at he
  rw [← abs_neg,he]
  refine (abs_sub _ _).trans (add_le_add ?_ hF)
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ weight z),abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact mul_le_mul hw.2 (pow_le_pow_left₀ (abs_nonneg _) (b.bound z hz) _)
    (sq_nonneg _) (by norm_num)

lemma grad (he : ε ≤ 1/8) (hz : z ∈ innerBox) :
    ε * |dx v z| ≤ cost K ∧ ε * |dy v z| ≤ cost K := by
  have hv := c2 (Blowup.lens_smooth b.reg z ε)
  have hp := b.ep
  have hi (p : Pt) (hh : p ∈ square 0 1) : Blowup.move z ε p ∈ box := by
    change |p.1 - (0:Pt).1| ≤ 1 ∧ |p.2 - (0:Pt).2| ≤ 1 at hh
    simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at hh
    apply inner_shift hz <;>
      simp only [Blowup.move,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos hp]
    · exact (mul_le_of_le_one_right hp.le hh.1).trans he
    exact (mul_le_of_le_one_right hp.le hh.2).trans he
  have hb : Uniform (square 0 1) (Blowup.lens z ε v) K := fun p hh => b.bound _ (hi p hh)
  have hl : Uniform (square 0 1) (lap (Blowup.lens z ε v)) (2*K^2+9) := by
    rw [Blowup.lens_lap (c2 b.reg)]
    exact fun p hh => b.scaled (hi p hh)
  have hx := local_dx_bound hv b.pos.le (by positivity) hb hl
  have hy := local_dy_bound hv b.pos.le (by positivity) hb hl
  rw [Blowup.lens_x (b.reg.differentiable (by simp))] at hx
  rw [Blowup.lens_y (b.reg.differentiable (by simp))] at hy
  simpa [Blowup.lens,Blowup.move,abs_mul,abs_of_pos hp,cost] using And.intro hx hy

end Cap

end Tangential.Wall.Automatic
