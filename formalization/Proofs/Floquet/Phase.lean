module
public import Proofs.Floquet.Basis

/-! Phase on the cover, unitary rotation and the real and imaginary
coordinates of a physical field. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin MeasureTheory
open scoped Topology ContDiff ComplexConjugate
variable {c : Cells} {T k β : ℝ} {u v : CField}

def join (f g : Field) : CField := fun p => (f p : ℂ) + (g p : ℂ)*Complex.I
def χ (k : ℝ) : CField := fun p => Complex.exp ((k*p.2:ℝ)*Complex.I)
def C (k : ℝ) : Field := fun p => Real.cos (k*p.2)
def S (k : ℝ) : Field := fun p => Real.sin (k*p.2)
def rot (k : ℝ) (f g : Field) := C k*f - S k*g

lemma join_re (f g : Field) (p : Pt) : (join f g p).re = f p := by simp [join]
lemma join_im (f g : Field) (p : Pt) : (join f g p).im = g p := by simp [join]
lemma join_eq (u : CField) : join (Complex.re ∘ u) (Complex.im ∘ u) = u :=
  funext fun _ => Complex.re_add_im _
lemma join_reg {f g : Field} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (join f g) := by
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
lemma C_reg (k : ℝ) : ContDiff ℝ ∞ (C k) := by unfold C; fun_prop
lemma S_reg (k : ℝ) : ContDiff ℝ ∞ (S k) := by unfold S; fun_prop
lemma norm_χ (k : ℝ) (p : Pt) : ‖χ k p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma χ_neg (k : ℝ) (p : Pt) : χ (-k) p = (χ k p)⁻¹ := by
  simp only [χ,neg_mul,Complex.ofReal_neg,Complex.exp_neg]
lemma χ_mul (k r : ℝ) (p : Pt) : χ (k+r) p = χ k p*χ r p := by
  simp only [χ,add_mul,Complex.ofReal_add,Complex.exp_add]
lemma χ_ne (k : ℝ) (p : Pt) : χ k p ≠ 0 := Complex.exp_ne_zero _
lemma χ_shift (hk : k*T = tau*β) (s z : ℝ) :
    χ k (s,z+T) = multiplier β * χ k (s,z) := by
  simp only [χ,mul_add,hk,Complex.ofReal_add,add_mul,Complex.exp_add,multiplier]
  exact mul_comm ..
lemma χ_trig (k : ℝ) (p : Pt) : χ k p = join (C k) (S k) p :=
  Complex.exp_ofReal_mul_I _
lemma χ_reg (k : ℝ) : ContDiff ℝ ∞ (χ k) := by
  rw [show χ k = _ from funext (χ_trig k)]
  exact join_reg (C_reg k) (S_reg k)
lemma unit_mul (β : ℝ) : ‖multiplier β‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma mul_ne (β : ℝ) : multiplier β ≠ 0 := Complex.exp_ne_zero _

lemma rot_re (k : ℝ) (f g : Field) :
    Complex.re ∘ (χ k*join f g) = rot k f g := by
  ext p
  simp only [Function.comp_apply,Pi.mul_apply,χ_trig,Complex.mul_re,join_re,join_im,rot,Pi.sub_apply]
lemma rot_im (k : ℝ) (f g : Field) :
    Complex.im ∘ (χ k*join f g) = rot k g (-f) := by
  ext p
  simp only [Function.comp_apply,Pi.mul_apply,χ_trig,Complex.mul_im,join_re,join_im,rot,
    Pi.sub_apply,Pi.neg_apply]
  ring

def lift (b : Frame c T) (k : ℝ) (x : Space T) : CField :=
  χ k*join (b.B x.ofLp.re) (b.B x.ofLp.im)

lemma lift_re (b : Frame c T) (k : ℝ) (x : Space T) :
    Complex.re ∘ lift b k x = rot k (b.B x.ofLp.re) (b.B x.ofLp.im) := rot_re ..
lemma lift_im (b : Frame c T) (k : ℝ) (x : Space T) :
    Complex.im ∘ lift b k x = rot k (b.B x.ofLp.im) (-(b.B x.ofLp.re : Field)) := rot_im ..

lemma lift_cont (b : Frame c T) (k : ℝ) (x : Space T) : Continuous (lift b k x) := by
  apply (χ_reg k).continuous.mul
  unfold join
  exact (Complex.continuous_ofReal.comp (b.B x.ofLp.re).continuous).add
    ((Complex.continuous_ofReal.comp (b.B x.ofLp.im).continuous).mul continuous_const)

lemma lift_twisted (b : Frame c T) (hk : k*T = tau*β) (x : Space T) :
    Twisted T β (lift b k x) := by
  intro s z
  have he (u : H T) : b.B u (s,z+T) = b.B u (s,z) := congrFun (b.period u) (s,z)
  simp only [lift,Pi.mul_apply,χ_shift hk,join,he,mul_assoc]

lemma twisted_modulus (h : Twisted T β u) : Period (fun p => ‖u p‖) T := by
  ext p
  simp only [shift,h _ _,norm_mul,unit_mul,one_mul]

lemma lift_bounded (b : Frame c T) (k : ℝ) (x : Space T) :
    ∃ B : ℝ, ∀ p, ‖lift b k x p‖ ≤ B := by
  refine ⟨‖b.B x.ofLp.re‖+‖b.B x.ofLp.im‖,fun p => ?_⟩
  rw [lift,Pi.mul_apply,norm_mul,norm_χ,one_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
  exact add_le_add ((b.B _).norm_coe_le_norm p) ((b.B _).norm_coe_le_norm p)

end Tangential.Floquet
