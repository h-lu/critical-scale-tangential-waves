module
public import Proofs.LevelPure.Weight

/-! The one-dimensional equation for the forced symmetric problem. -/
@[expose] public noncomputable section
namespace Tangential.LevelPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d : ℝ} {R u f V r : Field} {v : Jet}
  {x y : graph g.Ω} {q : Line}
variable (b : Setup g h R)

structure Forced (g : Geometry) (h : ℝ) (V R : Field) (d : ℝ) (f : Field) (v : Jet) : Prop where
  setup : Setup g h R
  potential : ContDiffOn ℝ ∞ V g.Ω
  pure : Pure g h R v
  rhs : L g.Ω f
  smooth : ContDiffOn ℝ ∞ f g.Ω
  equation : ∀ q, Scalar g.ell q → TubeWeak.eval g h V v.1 (lift g h R q) =
    d * ∫ x in g.Ω, f x * lift g h R q x

def source (g : Geometry) (h : ℝ) (V R : Field) (d : ℝ) (f : Field) (v : Jet) :=
  g.projected h (TubeLap.D g h V R) v.1 - d • g.projected h (weight g h R) f

namespace Forced
variable (e : Forced g h V R d f v)
include e

lemma equation_line :
    TubeWeak.equation g.ell h (g.projected h R v.1) (g.projected h (TubeLap.B g h R) v.1)
      (source g h V R d f v) := by
  intro q hq hp
  let b := e.setup
  have hr := TubeLap.base b
  have hf := e.pure.1.2.1
  have ht := e.equation q ⟨hq,hp⟩
  rw [pairing b ⟨hq,hp⟩ e.rhs,lift,TubeWeak.test_eval b hf (hr.times hq hp) e.potential] at ht
  have h₁ := TubeWeak.expr_int b hr e.potential hq hp hf
  have h₂ : IntegrableOn (fun y => q y * g.projected h (weight g h R) f y) (TubeWeak.H g) :=
    by
      obtain ⟨C,hC⟩ := (isCompact_Icc (a:=0) (b:=g.ell)).exists_bound_of_continuousOn
        hq.continuous.continuousOn
      apply (TubeWeak.integrable b e.rhs (profile b)).bdd_mul (c:=C)
        hq.continuous.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy using hC _ (Ico_subset_Icc_self hy)
  have he : (∫ y in TubeWeak.H g, TubeWeak.expr g h V v.1 R q y -
      d * (q y * g.projected h (weight g h R) f y)) = 0 := by
    rw [integral_sub h₁ (h₂.const_mul _),integral_const_mul,sub_eq_zero]
    unfold TubeWeak.expr
    apply mul_left_cancel₀ b.pos.ne'
    exact ht.trans (mul_left_comm ..)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [TubeWeak.expand b hr e.potential hq hf] with y hy
  rw [hy,source,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma relation : PeriodicWeak.Relation h (g.projected h R v.1)
    (g.projected h (TubeLap.B g h R) v.1) (source g h V R d f v) := by
  let b := e.setup
  have hr := TubeLap.base b
  have hf := e.pure.1.2.1
  have h₁ := proj_data b hf hr
  have h₂ := proj_data b hf (hr.velocity b)
  have h₃ := proj_data b hf (hr.action b e.potential)
  have h₄ := proj_data b e.rhs (profile b)
  have hs : PeriodicWeak.Datum g.ell (source g h V R d f v) := by
    refine ⟨fun z => ?_,h₃.int.sub (h₄.int.smul d)⟩
    rw [source,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,h₃.per z,h₄.per z]
  have ht := b.geo.length
  exact ⟨b.pos,h₁.loc ht,h₂.loc ht,hs.loc ht,PeriodicWeak.to_cover ht h₁ h₂ hs e.equation_line⟩

end Forced

end Tangential.LevelPure
