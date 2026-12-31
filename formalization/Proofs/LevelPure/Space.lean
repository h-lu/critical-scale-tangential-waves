module
public import Proofs.LevelEnergy.Lower

/-! Characterization of the symmetric physical subspace by equality of mass representatives. -/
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

def Fixed (b : Setup g h R) (x : graph g.Ω) :=
  (∀ᵐ z ∂μ (outside g), J g.Ω x z = 0) ∧
  ∀ᵐ p ∂μ (panel g h), J g.Ω x (chart g h p) = LevelAxis.trace b (J g.Ω x) p.1 * R p

lemma outside_ae {P : Pt → Prop} (hP : ∀ᵐ z ∂μ g.Ω, P z) :
    ∀ᵐ z ∂μ (outside g), P z :=
  hP.filter_mono (ae_mono (Measure.restrict_mono (show outside g ⊆ g.Ω from fun _ hx => hx.1) le_rfl))

lemma fixed_iff (hx : Rep x v) : Fixed b x ↔ Pure g h R v := by
  have ho := outside_ae (P:=fun z => J g.Ω x z = v.1 z) hx.val
  have hp : ∀ᵐ p ∂μ (panel g h), J g.Ω x (chart g h p) = g.tubeField h v.1 p :=
    restrict_panel (b.toTube.pull (P:=fun z => J g.Ω x z = v.1 z) hx.val)
  have ht : ∀ᵐ p ∂μ (panel g h), LevelAxis.trace b (J g.Ω x) p.1 = g.projected h R v.1 p.1 :=
    lift_first (LevelAxis.trace_rep b hx)
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨hx.form,hx.form,?_,?_⟩
    · filter_upwards [ho,ha] with z hz hh
      rw [← hz,hh,neg_zero]
    change ∀ᵐ p ∂μ (cover g h), g.tubeField h v.1 p =
      2*g.projected h R v.1 p.1*R p - g.tubeField h v.1 p
    apply from_panel b.geo
    · intro s z
      simp only [tube_period b.geo,b.periodic _ z,b.input.2.2.2.1 z s]
    filter_upwards [hp,ht,hb] with p h₁ h₂ h₃
    rw [h₁,h₂] at h₃
    linarith only [h₃]
  intro hv
  constructor
  · filter_upwards [ho,hv.2.2.1] with z hz hh
    change v.1 z = -v.1 z at hh
    linarith only [hz,hh]
  filter_upwards [hp,ht,Setup.reflects hv] with p h₁ h₂ h₃
  change g.tubeField h v.1 p = 2*g.projected h R v.1 p.1*R p - g.tubeField h v.1 p at h₃
  rw [h₁,h₂]
  linarith only [h₃]

def space (b : Setup g h R) : Submodule ℝ (graph g.Ω) where
  carrier := {x | Fixed b x}
  zero_mem' := by
    have hz : Rep (0 : graph g.Ω) 0 := by
      simpa only [zero_smul] using (represents (0 : graph g.Ω)).smul 0
    exact (fixed_iff b hz).mpr (Reflection.zero g h R)
  add_mem' := by
    intro x y hx hy
    exact (fixed_iff b ((represents x).add (represents y))).mpr
      (b.add ((fixed_iff b (represents x)).mp hx) ((fixed_iff b (represents y)).mp hy))
  smul_mem' := by
    intro a x hx
    exact (fixed_iff b ((represents x).smul a)).mpr
      (Reflection.smul ((fixed_iff b (represents x)).mp hx) a)

lemma iff_mem (hx : Rep x v) : x ∈ space b ↔ Pure g h R v := fixed_iff b hx

end Tangential.LevelPure
