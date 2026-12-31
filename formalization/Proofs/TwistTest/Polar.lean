module
public import Proofs.DeformTest.Pulse

/-! Hermitian polarization, linear in the first variable, obtained from the existing real pairing on twisted jets. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate

variable {T β : ℝ} {U : Field} {v w u : CJet}

def H (T : ℝ) (U : Field) (v w : CJet) : ℂ :=
  ⟨E T U v w,-E T U (Complex.I • v) w⟩

lemma rotate_cross (U : Field) (v w : CJet) (p : Pt) :
    Floquet.pairing U (Complex.I • v) w p = -Floquet.pairing U (Complex.I • w) v p := by
  simp only [Floquet.pairing,dot_apply,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

lemma H_comm (T : ℝ) (U : Field) (v w : CJet) : H T U v w = conj (H T U w v) := by
  apply Complex.ext
  · exact E_comm ..
  simp only [H,Complex.conj_im,neg_neg]
  rw [E,E,← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  rw [rotate_cross,neg_neg]

lemma H_self (hu : Matched U) (hv : TwistDomain T β v) :
    H T U v v = (twistQ T U v : ℂ) := by
  have hh := congrArg Complex.im (H_comm T U v v)
  apply Complex.ext
  · exact E_self hu hv
  · rw [Complex.conj_im] at hh
    rw [Complex.ofReal_im]
    linarith

lemma H_add (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w)
    (hx : TwistDomain T β u) : H T U (v+w) u = H T U v u + H T U w u := by
  apply Complex.ext
  · exact E_add hu hv hw hx
  · simp only [H,Complex.add_im,smul_add,E_add hu (hv.smul _) (hw.smul _) hx]
    ring

lemma left_real (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w) (a : ℂ) :
    E T U (a • v) w = a.re * E T U v w + a.im * E T U (Complex.I • v) w := by
  rw [E,E,E,← integral_const_mul,← integral_const_mul,
    ← integral_add ((pairing_int hu hv hw).const_mul _) ((pairing_int hu (hv.smul _) hw).const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Floquet.pairing,dot_apply,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

lemma H_scale (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w) (a : ℂ) :
    H T U (a • v) w = a * H T U v w := by
  apply Complex.ext
  · simp only [H,Complex.mul_re,left_real hu hv hw a]
    ring
  · simp only [H,Complex.mul_im,smul_smul,left_real hu hv hw (Complex.I*a),Complex.mul_re,
      Complex.I_re,Complex.I_im]
    ring

lemma H_right (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w) (a : ℂ) :
    H T U v (a • w) = conj a * H T U v w := by
  rw [H_comm,H_scale hu hw hv,map_mul,← H_comm]

lemma H_plus (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w)
    (hx : TwistDomain T β u) : H T U u (v+w) = H T U u v + H T U u w := by
  rw [H_comm,H_add hu hv hw hx,map_add,← H_comm,← H_comm]

lemma add_q (hu : Matched U) (hv : TwistDomain T β v) (hw : TwistDomain T β w) :
    twistQ T U (v+w) = twistQ T U v + twistQ T U w + 2 * (H T U v w).re := by
  have he := H_self hu (hv.add hw)
  rw [H_add hu hv hw (hv.add hw),H_plus hu hv hw hv,H_plus hu hv hw hw,
    H_self hu hv,H_self hu hw,H_comm T U w v] at he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.conj_re,Complex.ofReal_re] at hh
  linarith

end Tangential.TwistTest

