module
public import Proofs.TwistTest.Strict

/-! Scalar exponential tests with the prescribed Floquet multiplier. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open Twist

variable {T k β : ℝ} {c : Cells} {W Z : Field}

def cosine (k : ℝ) : Line := fun z => Real.cos (k*z)
def sine (k : ℝ) : Line := fun z => Real.sin (k*z)
def ph (k z : ℝ) := χ k (0,z)
def probe (k : ℝ) (Z : Field) := cjet (χ k * realField Z)

lemma line_profile {q : Line} (hs : ContDiff ℝ ∞ q)
    (h : ∃ C, ∀ z, |q z| ≤ C) (d : ∃ C, ∀ z, |deriv q z| ≤ C) (T : ℝ) :
    DeformTest.Profile (some T) q := by
  have he (f : Line) (hf : Continuous f) : MemLp f 2 (volume.restrict (spanZ (some T))) := by
    refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
    exact ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_Icc (a:=0) (b:=T))).mono_set
      Ioo_subset_Icc_self
  exact ⟨hs,he _ hs.continuous,he _ (hs.continuous_deriv (by simp)),h,d⟩

lemma cos_prof (T k : ℝ) : DeformTest.Profile (some T) (cosine k) := by
  refine line_profile (q:=cosine k) (by unfold cosine; fun_prop) ⟨1,fun _ => Real.abs_cos_le_one _⟩ ?_ T
  refine ⟨|k|,fun z => ?_⟩
  have h : HasDerivAt (cosine k) (-Real.sin (k*z)*k) z := by
    unfold cosine
    simpa using ((hasDerivAt_id' z).const_mul k).cos
  rw [h.deriv,abs_mul,abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

lemma sin_prof (T k : ℝ) : DeformTest.Profile (some T) (sine k) := by
  refine line_profile (q:=sine k) (by unfold sine; fun_prop) ⟨1,fun _ => Real.abs_sin_le_one _⟩ ?_ T
  refine ⟨|k|,fun z => ?_⟩
  have h : HasDerivAt (sine k) (Real.cos (k*z)*k) z := by
    unfold sine
    simpa using ((hasDerivAt_id' z).const_mul k).sin
  rw [h.deriv,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma period_Z (hc : c.Lines) (hw : Wave c.upper W T) (hz : UnitFrame W Z) : Period Z T := by
  have hs := hw.1.smooth hc.isUpper
  exact hz.toFrame.period (dy_smooth hs) (hw.2.2.1.dy (hs.differentiable (by simp)))

lemma components (hz : UnitFrame W Z) (k : ℝ) :
    reJet (probe k Z) = jet (test Z (cosine k)) ∧ imJet (probe k Z) = jet (test Z (sine k)) := by
  have h : ContDiff ℝ ∞ (χ k * realField Z) :=
    (χ_reg k).mul (Complex.ofRealCLM.contDiff.comp hz.smooth)
  have hd := h.differentiable (by simp)
  have hr : Complex.re ∘ (χ k * realField Z) = test Z (cosine k) := by
    ext p
    simp [χ_trig,join_re,realField,test,cosine,C,transverse,mul_comm]
  have hi : Complex.im ∘ (χ k * realField Z) = test Z (sine k) := by
    ext p
    simp [χ_trig,join_im,realField,test,sine,S,transverse,mul_comm]
  rw [probe,re_cjet hd,im_cjet hd,hr,hi]
  exact ⟨rfl,rfl⟩

lemma probe_fixed (hc : c.Lines) (hw : Wave c.upper W T) (hz : UnitFrame W Z)
    (hk : Twisted T β (χ k)) : Fixed T β Z (probe k Z) := by
  have hp : Twisted T β (χ k * realField Z) := by
    intro s z
    simp only [Pi.mul_apply,realField,hk _ _,(period_Z hc hw hz).fiber s z,mul_assoc]
  have h1 := admissible hz (cos_prof T k)
  have h2 := admissible hz (sin_prof T k)
  refine diagonal_twist hz.toFrame ⟨hw.2.1,hp,hp.dx,hp.dy,?_⟩
    (fun z => ⟨ph k z,fun _ => rfl⟩)
  rw [(components hz k).1,(components hz k).2]
  exact ⟨jet_weak (h1.smooth.of_le (by simp)),jet_weak (h2.smooth.of_le (by simp)),
    h1.confined,h2.confined⟩

lemma trial_fixed (hc : c.Lines) (hw : Wave c.upper W T) (hz : UnitFrame W Z)
    (β : ℝ) (i : Fin 2) : Fixed T β Z (twistedTrial T β W i) := by
  refine diagonal_twist hz.toFrame (trial_dom hc hw β i) ?_
  intro z
  obtain ⟨a,ha,_⟩ := hz.aligned z
  by_cases h : (0,z) ∈ Repeat.arc T (T/2) i
  · refine ⟨(multiplier β)^⌊z/T⌋ * (a:ℂ),fun s => ?_⟩
    have hh : (s,z) ∈ Repeat.arc T (T/2) i := h
    simp only [twistedTrial,windJet,wind,trial,Nodal.part,indicator_of_mem hh,ha,
      Complex.ofReal_mul,mul_assoc]
  · refine ⟨0,fun s => ?_⟩
    have hh : (s,z) ∉ Repeat.arc T (T/2) i := h
    simp [twistedTrial,windJet,wind,trial,Nodal.part,hh]

end Tangential.TwistTest

