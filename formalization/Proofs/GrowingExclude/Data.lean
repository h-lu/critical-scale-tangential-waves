module
public import Proofs.GrowthRate.Select

/-! Zero conserved pairing forces a translation with nonvanishing Cauchy data. -/
@[expose] public noncomputable section
namespace Tangential.GrowingExclude
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux GrowingSmooth GrowingWeak GrowingODE GrowthWeight GrowthGap GrowthRate

variable {V R U F W : Field} {ν η b : ℝ} {u : Jet} {c : Cells} {σ : Line}

lemma proj_smul (g f : Field) (b : ℝ) : proj g (b • f) = fun t => b * proj g f t := by
  ext z
  simp only [proj,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

lemma normal (a : Translation V R U) : proj (dy R) U = 0 := by
  ext t
  have hh (s : ℝ) : U (s,t) = proj R U t * R (s,t) := a.aligned _
  change (∫ s, U (s,t) * dy R (s,t)) = 0
  simp only [hh,mul_assoc,integral_const_mul]
  exact mul_eq_zero_of_right _ (proj_normal a.axis a.frame.unit _)

lemma data_translation (a : Translation V R U) (b η z : ℝ) :
    data R (b • U) η z = (b * proj R U z,b * deriv (proj R U) z) := by
  rw [data,proj_smul,proj_smul,normal a,
    ((a.signed.differentiable (by simp) z).hasDerivAt.const_mul b).deriv]
  simp

lemma nonzero (a : Translation V R U) (hb : b ≠ 0) (η z : ℝ) :
    data R (b • U) η z ≠ 0 := by
  rw [data_translation a]
  intro h
  have hz := (mul_eq_zero.mp (show b*proj R U z = 0 from congrArg Prod.fst h)).resolve_left hb
  exact (mul_ne_zero hb (a.simple hz)) (congrArg Prod.snd h)

lemma proportional (hc : c.Lines) (hw : PositiveCell c.upper W)
    (ha : Allows c W R ν) (hη : η ∈ Icc 0 1)
    (h : Reduced (potential c W) R η u) (k : Realizes (potential c W) R η u F)
    (a : Translation (potential c W) R U)
    (hg : Controlled u.1 (fun t => ν*|t|)) (hn : ¬ u.1 =ᵐ[volume] 0)
    (hz : bracket R U η u = 0) : ∃ b : ℝ, b ≠ 0 ∧ F = b • U := by
  obtain ⟨b,he⟩ := rigidity hc hw ha hη h k a hg hz
  refine ⟨b,fun hb => hn (k.val.trans ?_),he⟩
  rw [he,hb,zero_smul]

end Tangential.GrowingExclude

