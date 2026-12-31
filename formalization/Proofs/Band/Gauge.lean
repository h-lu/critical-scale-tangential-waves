module
public import Proofs.Twist.Counts

/-! Reduction of an arbitrary multiplier to the bounded angular shift
τ fract(β)/T and the corresponding change of jet. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set MeasureTheory Floquet Twist
open scoped ContDiff
variable {T k β : ℝ} {v : CField} {f : CJet}

def freq (T β : ℝ) := tau * Int.fract β / T
lemma freq_range (ht : 0 < T) (β : ℝ) : freq T β ∈ Icc 0 (tau/T) :=
  ⟨div_nonneg (mul_nonneg tau_pos.le (Int.fract_nonneg _)) ht.le,
   div_le_div_of_nonneg_right (mul_le_of_le_one_right tau_pos.le (Int.fract_lt_one _).le) ht.le⟩

lemma reduced (β : ℝ) : multiplier (Int.fract β) = multiplier β := by
  have he : multiplier (⌊β⌋:ℤ) = 1 := integer_iff.mp ⟨⌊β⌋,rfl⟩
  have hm : multiplier (Int.fract β + (⌊β⌋:ℤ)) = multiplier (Int.fract β)*multiplier (⌊β⌋:ℤ) := by
    simp only [multiplier,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [Int.fract_add_floor,he,mul_one] at hm
  exact hm.symm

def back (k : ℝ) : CJet →ₗ[ℂ] CJet where
  toFun f := (χ (-k)*f.1,χ (-k)*f.2.1,χ (-k)*(f.2.2 - ((k:ℂ)*Complex.I) • f.1))
  map_add' f g := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add,smul_add]
    congr 2
    simp only [mul_sub,mul_add]
    abel
  map_smul' z f := by
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,mul_smul_comm]
    rw [smul_comm ((k:ℂ)*Complex.I) z,← smul_sub,mul_smul_comm]
    rfl

lemma back_period (ht : 0 < T) (hv : Twisted T β v) :
    Twisted T 0 (χ (-freq T β)*v) := by
  intro s z
  have hk : freq T β*T = tau*Int.fract β := div_mul_cancel₀ _ ht.ne'
  simp only [Pi.mul_apply,χ_neg,χ_shift hk,reduced,hv _ _,
    integer_iff.mp (show IntegerTwist 0 from ⟨0,by simp⟩),one_mul]
  rw [mul_inv_rev, mul_assoc,inv_mul_cancel_left₀ (mul_ne _)]

lemma back_jet (k : ℝ) (h : Differentiable ℝ v) : back k (cjet v) = cjet (χ (-k)*v) := by
  refine Prod.ext rfl (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
  · change χ (-k) p*cDx v p = cDx (χ (-k)*v) p
    exact (deriv_const_mul_field (v:=fun s => v (s,p.2)) (χ (-k) p)).symm
  change χ (-k) p*(cdy v p - ↑k * Complex.I * v p) = cdy (χ (-k)*v) p
  have hh := ((((hasDerivAt_id' p.2).const_mul (-k)).ofReal_comp.mul_const Complex.I).cexp.mul
    (c_slice_y h p).hasDerivAt).deriv
  refine Eq.trans ?_ hh.symm
  simp only [χ,cdy,Complex.ofReal_neg,mul_one,Prod.mk.eta]
  ring

lemma weighted_iff : Confined (slab T) (reJet f) ∧ Confined (slab T) (imJet f) ↔
    CL2 T f.1 ∧ CL2 T f.2.1 ∧ CL2 T f.2.2 ∧ CL2 T (realField normalWeight*f.1) := by
  have hr : Complex.re ∘ (realField normalWeight*f.1) = normalWeight*(reJet f).1 := by
    ext p
    simp [realField,reJet,splitJet]
  have hi : Complex.im ∘ (realField normalWeight*f.1) = normalWeight*(imJet f).1 := by
    ext p
    simp [realField,imJet,splitJet]
  have hd {v : CField} (h : L2Cell (some T) (Complex.re ∘ v))
      (g : L2Cell (some T) (Complex.im ∘ v)) : CL2 T v := by
    rw [← join_eq v]
    exact join_l2 h g
  rw [confined_iff,confined_iff,← hr,← hi]
  exact ⟨fun h => ⟨hd h.1.1.1 h.2.1.1,hd h.1.1.2.1 h.2.1.2.1,
      hd h.1.1.2.2 h.2.1.2.2,hd h.1.2 h.2.2⟩,
    fun ⟨a,b,c,d⟩ => ⟨⟨⟨a.re,b.re,c.re⟩,d.re⟩,⟨⟨a.im,b.im,c.im⟩,d.im⟩⟩⟩

lemma back_domain (h : TwistDomain T β (cjet v)) (hv : ContDiff ℝ 2 v) :
    TwistDomain T 0 (back (freq T β) (cjet v)) := by
  let k := freq T β
  have hp := back_period h.1 h.2.1
  have he := back_jet k (hv.differentiable (by decide))
  have hr : ContDiff ℝ 2 (χ (-k)*v) := ((χ_reg (-k)).of_le (by simp)).mul hv
  have hi := (weighted_iff.mp ⟨h.real.2,h.imag.2⟩).2.2.2
  have hh : Confined (slab T) (reJet (back k (cjet v))) ∧
      Confined (slab T) (imJet (back k (cjet v))) := by
    refine weighted_iff.mpr ⟨phase_l2 _ h.l2,phase_l2 _ h.x,phase_l2 _
      (h.y.sub (h.l2.const_smul ((k:ℂ)*Complex.I))),?_⟩
    change CL2 T (realField normalWeight*(χ (-k)*(cjet v).1))
    rw [mul_left_comm]
    exact phase_l2 _ hi
  rw [he] at hh
  rw [show freq T β = k from rfl,he]
  refine ⟨h.1,hp,hp.dx,hp.dy,?_,?_,hh⟩
  · rw [re_cjet (hr.differentiable (by decide))]
    exact jet_weak ((cont_re hr).of_le (by decide))
  rw [im_cjet (hr.differentiable (by decide))]
  exact jet_weak ((cont_im hr).of_le (by decide))

end Tangential.Band
