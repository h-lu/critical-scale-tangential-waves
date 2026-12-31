module
public import Proofs.Twist.Bound

/-! Bounded Jacobi rigidity on the covering plane and the Floquet multiplier. -/
@[expose] public noncomputable section
namespace Tangential.Twist
open Floquet Set MeasureTheory
open scoped ContDiff
variable {c : Cells} {U W f : Field} {T β : ℝ} {v : CField} {F : ℝ → Field} {P : Line}

lemma integer_iff : IntegerTwist β ↔ multiplier β = 1 := by
  have he (n : ℤ) : (n:ℂ)*(2*Real.pi*Complex.I) = ↑(tau*(n:ℝ))*Complex.I := by
    simp only [tau,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    ring
  rw [multiplier,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,(he n).symm⟩
  rintro ⟨n,hn⟩
  rw [he] at hn
  exact ⟨n,mul_left_cancel₀ tau_pos.ne' (Complex.ofReal_injective
    (mul_right_cancel₀ Complex.I_ne_zero hn))⟩

def realField (f : Field) : CField := fun p => ↑(f p)
lemma real_re (f : Field) : Complex.re ∘ realField f = f := funext fun _ => Complex.ofReal_re _
lemma real_im (f : Field) : Complex.im ∘ realField f = 0 := funext fun _ => Complex.ofReal_im _

lemma real_twisted (hb : IntegerTwist β) (hp : Period f T) : Twisted T β (realField f) := by
  intro s z
  rw [integer_iff.mp hb,one_mul,realField,realField,show f (s,z+T) = _ from congrFun hp (s,z)]

lemma kernel_real (hb : IntegerTwist β) (h : CellKernel (some T) U f) :
    TwistEquation T β U 0 (realField f) := by
  refine equation_iff.mpr ⟨Complex.ofRealCLM.contDiff.comp h.1,real_twisted hb h.2.1.2,
    h.2.2.1.ofReal,?_,?_⟩
  · rw [real_re]
    intro p
    linarith only [h.2.2.2 p]
  rw [real_im]
  simp [lap]

lemma translation (hc : c.Lines) (hw : Wave c.upper W T) (hb : IntegerTwist β) :
    TwistEquation T β (c.U W) 0 (realField (dy W)) :=
  kernel_real hb (hw.1.dy_kernel hc.isUpper (t:=some T) ⟨hw.2.1,hw.2.2.1⟩ hw.2.1)

lemma tangent_ne (hw : Wave c.upper W T) : realField (dy W) ≠ 0 := by
  intro h
  apply hw.least.varies.dy_ne (hw.1.1.1.differentiable (by decide))
  rw [← real_re (dy W),h]
  ext p
  simp

lemma zero_class (h : ValleyPath c F P) (hw : Wave c.upper W T)
    (hv : TwistEquation T β (c.U W) 0 v) :
    ∃ z : ℂ, v = z • realField (dy W) := by
  obtain ⟨r⟩ := resolution h.lines hw.1 hw.2.1 hw.2.2.1 β
  obtain ⟨B,hB⟩ := r.bounded hv
  obtain ⟨hr,_,_,hr',hi'⟩ := equation_iff.mp hv
  have h1 : BoundedField (Complex.re ∘ v) :=
    ⟨B,fun p _ => (Complex.abs_re_le_norm _).trans (hB p)⟩
  have h2 : BoundedField (Complex.im ∘ v) :=
    ⟨B,fun p _ => (Complex.abs_im_le_norm _).trans (hB p)⟩
  obtain ⟨x,hx⟩ := h.bounded_jacobi hw.1 hw.least
    ⟨cont_re hr,fun p => by rw [hr',sub_zero]; ring,h1.subexp⟩ h1
  obtain ⟨y,hy⟩ := h.bounded_jacobi hw.1 hw.least
    ⟨cont_im hr,fun p => by rw [hi',sub_zero]; ring,h2.subexp⟩ h2
  refine ⟨↑x+↑y*Complex.I,?_⟩
  rw [← join_eq v,hx,hy]
  funext p
  simp [join,realField]
  ring

lemma zero_iff (h : ValleyPath c F P) (hw : Wave c.upper W T) (hb : IntegerTwist β) :
    TwistEquation T β (c.U W) 0 v ↔ ∃ z : ℂ, ∀ p, v p = z*dy W p :=
  ⟨fun hv => by
    obtain ⟨z,hz⟩ := zero_class h hw hv
    exact ⟨z,fun p => congrFun hz p⟩,by
    rintro ⟨z,hz⟩
    rw [show v = z • realField (dy W) from funext hz]
    exact (translation h.lines hw hb).smul z⟩

lemma no_mode (h : ValleyPath c F P) (hw : Wave c.upper W T) (hb : ¬IntegerTwist β) :
    ¬ TwistMode T β (c.U W) 0 v := by
  rintro ⟨hv,hn⟩
  apply hb
  obtain ⟨z,hz⟩ := zero_class h hw hv
  have hp : ∀ p : Pt, v (p.1,p.2+T) = v p := by
    intro p
    rw [hz,Pi.smul_apply,Pi.smul_apply,realField,realField,
      show dy W (p.1,p.2+T) = _ from congrFun
        (hw.2.2.1.dy (hw.1.1.1.differentiable (by decide))) p]
  obtain ⟨p,hp'⟩ := Function.ne_iff.mp hn
  apply integer_iff.mpr
  apply mul_right_cancel₀ (show v p ≠ 0 from hp')
  rw [one_mul,← hv.2.1,hp p]

end Tangential.Twist
