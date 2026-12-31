module
public import Proofs.PhaseDecay.Normal

/-! A translated unit interval and the integral form of the first order Taylor remainder. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

def slide (s : ℝ) (f : E → Line) : E → Line := fun p t => f p (s+t)

lemma shift_weight {s t : ℝ} (ha : 0 < a) :
    exp (-a*|s+t|) ≤ exp (a*|s|) * exp (-a*|t|) := by
  rw [← exp_add,exp_le_exp]
  have hh : |t| ≤ |s+t| + |s| := by simpa using abs_sub (s+t) s
  linarith [mul_le_mul_of_nonneg_left hh ha.le]

lemma Param.slide (h : Param U f) (s : ℝ) : Param U (PhaseDecay.slide s f) := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨h.opened,fun p hp t => h.base.smooth p hp (s+t),
      h.base.joint.comp (f:=fun z : E × ℝ => (z.1,s+z.2)) (by fun_prop)
        (fun z hz => ⟨hz.1,mem_univ _⟩),?_⟩
    intro p hp a ha
    obtain ⟨B,hB,hh⟩ := h.fast p hp a ha
    refine ⟨B*exp (a*|s|),by positivity,?_⟩
    filter_upwards [hh] with y hy t
    rw [mul_assoc]
    exact (hy _).trans (mul_le_mul_of_nonneg_left (shift_weight ha) hB.le)
  | succ n ih => exact ⟨ih h,fun v => ih (h.next v)⟩

def average (f : E → Line) : E → Line := fun p s =>
  ∫ t in (0:ℝ)..1, (1-t)*f p (s+t)

lemma Param.weighted (h : Param U f) (s : ℝ) :
    Param U (fun p t => (1-t)*f p (s+t)) := by
  have ht := (Rates.higher_const Unit 1 0).base.2.sub (Rates.higher_x Unit 0).base.2
  exact (normal (u:=fun t => 1-t) h.opened (by fun_prop) ht).mul (h.slide s)

lemma Param.average_smooth [FiniteDimensional ℝ E] (h : Param U f)
    (hp : p ∈ U) (s : ℝ) : ContDiffAt ℝ ∞ (fun q => average f q s) p :=
  ((h.weighted s).integral_smooth 0 1).contDiffAt (h.opened.mem_nhds hp)

lemma Param.average_joint (h : Param U f) :
    ContinuousOn (Function.uncurry (average f)) (U ×ˢ univ) := by
  let S := U ×ˢ (univ : Set ℝ)
  let W := fun z : S => fun t : ℝ => (1-t)*f z.val.1 (z.val.2+t)
  have hc : Continuous (Function.uncurry W) := by
    have he : Continuous (fun z : S × ℝ => (z.1.val.1,z.1.val.2 + z.2)) := by fun_prop
    exact (continuous_const.sub continuous_snd).mul (h.base.joint.comp_continuous he
      fun z => ⟨z.1.property.1,mem_univ _⟩)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=W) hc 0 1)

lemma Param.average_fast (h : Param U f) : Fast U (average f) := by
  intro p hp a ha
  obtain ⟨B,hB,hh⟩ := h.fast p hp a ha
  refine ⟨B*exp a,by positivity,?_⟩
  filter_upwards [hh] with y hy s
  rw [average,← Real.norm_eq_abs]
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖(1-t)*f y (s+t)‖ ≤ B*exp a*exp (-a*|s|) := by
    intro t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),mul_assoc B]
    refine (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans
      ((hy _).trans (mul_le_mul_of_nonneg_left ?_ hB.le))
    rw [add_comm s]
    exact (shift_weight ha).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_of_le_one_right ha.le (by rw [abs_of_nonneg ht.1]; exact ht.2)))
      (exp_pos _).le)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun t => (1-t)*f y (s+t))
    (fun t ht => hb t (by simpa only [uIcc_of_le zero_le_one] using
      (uIoc_subset_uIcc ht : t ∈ uIcc (0:ℝ) 1)))

lemma Param.average_param [FiniteDimensional ℝ E] (h : Param U f) :
    Param U (average f) := by
  intro n
  induction n generalizing f with
  | zero =>
    exact ⟨h.opened,fun _ hp => h.average_smooth hp,h.average_joint,h.average_fast⟩
  | succ n ih =>
    refine ⟨ih h,fun v => (ih (h.next v)).congr ?_⟩
    intro p hp
    funext s
    rw [step,show (fun y => average f y s) =
      (fun y => ∫ t in (0:ℝ)..1, (1-t)*f y (s+t)) from rfl,
      (h.weighted s).step_integral hp 0 1 v]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [step,fderiv_const_mul (h.base.diff hp (s+t)),smul_apply,smul_eq_mul]

end Tangential.PhaseDecay
