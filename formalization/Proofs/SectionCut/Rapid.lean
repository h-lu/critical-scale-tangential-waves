module
public import Proofs.SectionCut.Jacobian

/-! The cut section retains uniform decay, and each individual cut has all exponential moments. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {g : Geometry} {ι : Type*} {h : ι → ℝ} {F : ι → Field} {a : ℝ}

lemma cut_control (hv : ∀ n, Valid g (h n)) (hf : Control (-a) F) :
    Control (-a) (fun n => cut (h n) (F n)) :=
  (trim_reg.horizontal (fun n => (hv n).root)).mul hf

lemma cut_rapid (hv : ∀ n, Valid g (h n)) (ha : 0 < a) (hf : Control (-a) F)
    (n : ι) : SmoothRapid (cut (h n) (F n)) := by
  have hh := cut_control hv hf
  have hp := sqrt_pos.mpr (hv n).pos
  refine ordered (fun _ => hh.smooth n) (fun i j b hb => ?_)
  obtain ⟨C,hC,hk⟩ := (hh.mixed_est i j).mono (neg_nonpos.mpr ha.le)
  simp only [zero_mul,exp_zero,mul_one] at hk
  refine ⟨C*exp (b/√(h n)),by positivity,fun _ p => ?_⟩
  dsimp only
  rcases le_or_gt |√(h n)*p.1| 1 with he|he
  · rw [abs_mul,abs_of_pos hp] at he
    refine (hk n p).trans ?_
    rw [mul_assoc,← exp_add]
    apply le_mul_of_one_le_right hC.le
    rw [one_le_exp_iff,neg_mul,← sub_eq_add_neg,sub_nonneg,le_div_iff₀ hp,mul_assoc]
    rw [mul_comm _ (√(h n))]
    exact mul_le_of_le_one_right hb.le he
  rw [mixed_germ (cut_off (F n) he),mixed_eq,Function.iterate_fixed dy_zero,
    Function.iterate_fixed dx_zero,Pi.zero_apply,abs_zero]
  positivity

lemma cut_shift (F : Field) (h z : ℝ) :
    shift (cut h F) z = cut h (shift F z) := rfl

lemma section_shift (F : Field) (z y : ℝ) :
    sectionSq (shift F z) y = sectionSq F (y+z) := rfl

lemma size_shift (F : Field) (z : ℝ) : size (shift F z) 0 = size F z := by
  rw [size,size,section_shift,zero_add]

end Tangential.SectionCut
