module
public import Proofs.Stress.Sign

/-! The even-axis extension of the radial derivative Γ. Its value on
the axis is exactly the second-derivative convention in Waves.Normal. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory
open scoped ContDiff

def radial (f : Field) : Field := fun x => Gamma (fun s => f (s,x.2)) x.1

structure Axial (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  even : ∀ s z, f (-s,z) = f (s,z)

variable {f g : Field} {V : Line}

lemma radial_zero (f : Field) (z : ℝ) : radial f (0,z) = -dx (dx f) (0,z) := by
  simp [radial,Gamma,dx]

lemma radial_of_ne (f : Field) {x : Pt} (hx : x.1 ≠ 0) : radial f x = -dx f x / x.1 := by
  simp [radial,Gamma,dx,hx]

lemma radial_line (p : Line) : radial (liftLine p) = liftLine (Gamma p) := rfl

lemma radial_section (f : Field) (n : ℕ) (z : ℝ) :
    (fun s => (radial^[n] f) (s,z)) = Gamma^[n] (fun s => f (s,z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
    rfl

namespace Axial
variable (h : Axial f)
include h

lemma diff : Differentiable ℝ f := h.smooth.differentiable (by simp)
lemma odd (s z : ℝ) : dx f (-s,z) = -dx f (s,z) :=
  neg_deriv_even (w := fun t => f (t,z)) (fun t => (slice_x h.diff (t,z)).differentiableAt)
    (fun t => h.even t z) s

lemma axis (z : ℝ) : dx f (0,z) = 0 := by
  have hh := h.odd 0 z
  rw [neg_zero] at hh
  linarith

lemma coord (x : Pt) : x.1 * radial f x = -dx f x := by
  obtain ⟨s,z⟩ := x
  rcases eq_or_ne s 0 with rfl|hs
  · simp [h.axis]
  rw [radial_of_ne _ (x := (s,z)) hs]
  exact mul_div_cancel₀ _ hs

lemma segment (s z : ℝ) :
    radial f (s,z) = ∫ r in Ioc (0:ℝ) 1, -dx (dx f) (r*s,z) := by
  by_cases hs : s = 0
  · simp [hs,radial_zero,Real.volume_real_Ioc]
  have hd := diff_dx (c2 h.smooth)
  have h1 (r : ℝ) : HasDerivAt (fun t => dx f (t*s,z)) (dx (dx f) (r*s,z)*s) r := by
    have hh := (slice_x hd (r*s,z)).comp r ((hasDerivAt_id' r).mul_const s)
    simpa only [one_mul] using! hh
  have hc : Continuous (fun r => dx (dx f) (r*s,z)*s) :=
    ((cont_ddx (c2 h.smooth)).comp ((continuous_id.mul continuous_const).prodMk
      continuous_const)).mul continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => h1 t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_mul_const,one_mul,zero_mul,
    h.axis,sub_zero] at hi
  rw [radial_of_ne _ (x := (s,z)) hs,integral_neg]
  change -dx f (s,z)/s = _
  rw [← hi,neg_div, mul_div_cancel_right₀ _ hs]

lemma next : Axial (radial f) := by
  constructor
  · let F : Pt → ℝ → ℝ := fun x r => -dx (dx f) (r*x.1,x.2)
    have hc : ContDiff ℝ ∞ (Function.uncurry F) :=
      ((dx_smooth (dx_smooth h.smooth)).comp
        ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
          (contDiff_snd.comp contDiff_fst))).neg
    rw [show radial f = fun x => ∫ r in Ioc (0:ℝ) 1, F x r from funext fun x => h.segment _ _]
    exact ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne hc
  · intro s z
    by_cases hs : s = 0
    · rw [hs,neg_zero]
    rw [radial_of_ne _ (x := (-s,z)) (neg_ne_zero.mpr hs),radial_of_ne _ (x := (s,z)) hs]
    simp [h.odd,div_neg,neg_div]

lemma iter (n : ℕ) : Axial (radial^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

lemma add (k : Axial g) : Axial (f+g) :=
  ⟨h.smooth.add k.smooth,fun s z => by simp [h.even,k.even]⟩
lemma sub (k : Axial g) : Axial (f-g) :=
  ⟨h.smooth.sub k.smooth,fun s z => by simp [h.even,k.even]⟩
lemma mul (k : Axial g) : Axial (f*g) :=
  ⟨h.smooth.mul k.smooth,fun s z => by simp [h.even,k.even]⟩
lemma neg : Axial (-f) := ⟨h.smooth.neg,fun s z => by simp [h.even]⟩
lemma smul (a : ℝ) : Axial (a • f) := ⟨h.smooth.const_smul a,fun s z => by simp [h.even]⟩
lemma dy : Axial (Tangential.dy f) := by
  refine ⟨dy_smooth h.smooth,fun s z => ?_⟩
  unfold Tangential.dy
  simp only [h.even]

end Axial

lemma PositiveCell.axial (hw : PositiveCell V f) (hV : IsUpper V) : Axial f :=
  ⟨hw.smooth hV,(hw.normal hV).2.1⟩
lemma IsUpper.axial (hV : IsUpper V) : Axial (liftLine V) :=
  ⟨contDiff_line hV.smooth,fun s _ => hV.even s⟩

end Tangential

