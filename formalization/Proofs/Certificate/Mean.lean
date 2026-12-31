module
public import Proofs.Certificate.Accuracy
public import Waves.Analysis

/-! Integrate a finite real exponential sum on the unit normal
interval and one whole angular period. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Set MeasureTheory Real

def box := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) tau
def avg (f : Field) := (∫ p in box, f p) / tau

lemma box_int {f : Field} (h : Continuous f) : IntegrableOn f box :=
  (h.integrableOn_Icc (a:=(0,0)) (b:=(1,tau))).mono_set fun _ hx =>
    ⟨⟨hx.1.1.le,hx.2.1.le⟩,hx.1.2.le,hx.2.2.le⟩

lemma avg_add {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    avg (f+g) = avg f + avg g := by
  rw [avg,avg,avg,integral_add' (box_int hf) (box_int hg),add_div]

lemma avg_const (a : ℝ) (f : Field) : avg (fun p => a*f p) = a * avg f := by
  rw [avg,avg,integral_const_mul,mul_div_assoc]

lemma avg_prod {f : Field} (h : Continuous f) :
    avg f = (∫ x in (0:ℝ)..1, ∫ z in (0:ℝ)..tau, f (x,z))/tau := by
  have ht : 0 ≤ tau := by unfold tau; positivity
  have he (a : ℝ) (ha : 0 ≤ a) (g : ℝ → ℝ) :
      (∫ x in (0:ℝ)..a, g x) = ∫ x in Ioo 0 a, g x := by
    rw [intervalIntegral.integral_of_le ha,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  unfold avg box
  rw [he _ zero_le_one]
  simp_rw [he tau ht]
  exact congrArg (· / tau) (setIntegral_prod f (μ:=volume) (ν:=volume) (box_int h))

lemma mean_cos (a : ℝ) (j : ℤ) :
    (∫ z in (0:ℝ)..tau, cos (a+j*z)) = if j = 0 then tau*cos a else 0 := by
  split
  next h => simp [h,intervalIntegral.integral_const]
  next h =>
    have hd (z : ℝ) : HasDerivAt (fun t => sin (a+j*t)) (cos (a+j*z)*j) z := by
      simpa using (((hasDerivAt_id' z).const_mul (j:ℝ)).const_add a).sin
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=tau) (fun z _ => hd z)
      ((by fun_prop : Continuous fun z => cos (a+j*z)*j).intervalIntegrable ..)
    rw [intervalIntegral.integral_mul_const,mul_zero,add_zero,
      show sin (a+j*tau) = sin a from sin_add_int_mul_two_pi a j,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast h)

def mode (r : ℕ) (a : Atom) : Field :=
  fun p => p.1^(2*r)*cos (phase a (π*p.1) p.2)
def waveSum (r : ℕ) (x : Series) : Field :=
  fun p => p.1^(2*r)*re x (π*p.1) p.2

lemma mode_cont (r : ℕ) (a : Atom) : Continuous (mode r a) := by
  unfold mode phase
  fun_prop

lemma mode_avg (r : ℕ) (a : Atom) :
    avg (mode r a) = if a.j = 0 then moment r a.i.natAbs else 0 := by
  rw [avg_prod (mode_cont ..)]
  simp only [mode,phase,intervalIntegral.integral_const_mul,mean_cos]
  split
  next _ =>
    have hv (x : ℝ) : cos (a.i*(π*x)) = cos (↑a.i.natAbs*π*x) := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,mul_assoc]
      rcases le_total 0 (a.i:ℝ) with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,neg_mul,cos_neg]
    simp only [hv]
    simp_rw [mul_left_comm (_ ^ (2*r)) tau,intervalIntegral.integral_const_mul]
    exact mul_div_cancel_left₀ _ (by unfold tau; positivity)
  next _ => simp

lemma wave_cons (r : ℕ) (a : Atom) (x : Series) :
    waveSum r (a::x) = (fun p => (a.v:ℝ)*mode r a p) + waveSum r x := by
  ext p
  simp only [waveSum,re,mode,Pi.add_apply]
  ring

lemma wave_cont (r : ℕ) (x : Series) : Continuous (waveSum r x) := by
  induction x with
  | nil =>
    have h : waveSum r [] = 0 := funext fun p => by simp [waveSum,re]
    rw [h]
    exact continuous_const
  | cons a l ih =>
    rw [wave_cons]
    exact (continuous_const.mul (mode_cont ..)).add ih

end Tangential.Certificate
