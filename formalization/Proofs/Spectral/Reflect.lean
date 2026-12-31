module
public import Proofs.Spectral.Shift
public import Proofs.Rectangle.Panels

/-! Conversion from the real part of a complex exponential to a
product of cosines on the Neumann square. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate Real MeasureTheory
variable {f g : Field} {i j : ℕ}

def mirror (f : Field) := ∀ x z, f (x,tau-z) = f (x,z)
def onSquare (f : Field) : Field := fun p => f (p.1,π*p.2)

lemma mirror.of_even (hp : Period f tau) (he : EvenZ f) : mirror f := by
  intro x z
  rw [sub_eq_neg_add]
  exact (congrFun hp (x,-z)).trans (he x z)

lemma mirror.mul (h : mirror f) (k : mirror g) : mirror (f*g) :=
  fun x z => congrArg₂ (· * ·) (h x z) (k x z)

lemma arc (hf : Continuous f) (hm : mirror f) (x : ℝ) (i j : ℕ) :
    (∫ z in (0:ℝ)..tau, wave f i j (x,z)) =
      tau * ∫ y in Rect.seg, (onSquare f * Rect.e (i,j)) (x,y) := by
  let w := fun z => wave f i j (x,z)
  have hw : Continuous w := (wave_continuous hf i j).comp (continuous_const.prodMk continuous_id)
  have hr := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) w tau
  rw [show tau-π = π by rw [tau]; ring,sub_zero] at hr
  have he : (fun z => w z + w (tau-z)) =
      fun z => 2*(f (x,z)*(cos (i*(π*x))*cos (j*z))) := by
    ext z
    have h : cos (i*(π*x)+j*(tau-z)) = cos (i*(π*x)-j*z) := by
      rw [tau,show (i:ℝ)*(π*x)+j*(2*π-z)=i*(π*x)-j*z+j*(2*π) by ring,
        cos_add_nat_mul_two_pi]
    simp only [w,wave,hm x z,h]
    rw [cos_sub,cos_add]
    ring
  change (∫ z in (0:ℝ)..tau, w z) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable _ π)
    (hw.intervalIntegrable ..),← hr,← intervalIntegral.integral_add (hw.intervalIntegrable ..)
    ((show Continuous (fun z => w (tau-z)) from hw.comp (continuous_const.sub continuous_id)).intervalIntegrable ..),he,
    intervalIntegral.integral_const_mul,Rect.seg,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun z => f (x,z)*(cos (i*(π*x))*cos (j*z))) pi_pos.ne'
  rw [smul_eq_mul,mul_zero,mul_one] at h
  simp only [Pi.mul_apply,onSquare,Rect.e,Rect.C,h,tau]
  rw [mul_assoc (2:ℝ) π (π⁻¹*_),mul_inv_cancel_left₀ pi_pos.ne']

lemma avg_onSquare (hf : Continuous f) (hm : mirror f) (i j : ℕ) :
    avg (wave f i j) = Rect.M (onSquare f) (Rect.e (i,j)) := by
  have ho : Continuous (onSquare f) :=
    hf.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have h := setIntegral_prod (μ:=volume) (ν:=volume) _ (s:=Rect.seg) (t:=Rect.seg)
    (Rect.int (ho.mul (Rect.cont (i,j))))
  refine Eq.trans ?_ h.symm
  rw [avg_prod (wave_continuous hf i j)]
  simp_rw [arc hf hm]
  rw [intervalIntegral.integral_const_mul,mul_div_cancel_left₀ _ (by unfold tau; positivity),
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  rfl

end Tangential.Spectral
