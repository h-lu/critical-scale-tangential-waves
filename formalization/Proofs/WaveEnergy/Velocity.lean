module
public import Proofs.WaveEnergy.Curve

/-! Identification of the velocity in the form domain and in the physical mass space. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

variable (z : Data d h I n)
include z

lemma tangent_eq [CompactSpace (↥(closure g.Ω))] (δ : ℝ) :
    includeC (Wall.domain d.geo) (deriv (curve d h I) δ) = tangent d h I δ := by
  have he : phaseDeriv (trial d h I) δ = √(2*I) • psi d h I δ :=
    funext fun x => (phase_derivative z.toCircuit δ x).deriv
  have ht := packed_deriv (g:=g) (Y:=trial d h I) (WaveTrial.smooth z.toCircuit) δ
  have hs : pack g (phaseDeriv (trial d h I) δ) = √(2*I) • pack g (psi d h I δ) := by
    rw [he]
    have hu := (phase_test z.toCircuit δ).1.continuous.continuousOn (s:=g.closed)
    exact ContinuousMap.ext fun x => by
      rw [pack_at (show ContinuousOn (√(2*I) • psi d h I δ) g.closed from continuousOn_const.smul hu),ContinuousMap.smul_apply,pack_at hu]; rfl
  rw [hs] at ht
  have hr := (readC (Wall.domain d.geo)).hasFDerivAt.comp_hasDerivAt δ
    (z.solved.1.differentiable (by simp) δ).hasDerivAt
  erw [show curve d h I = _ from funext (curve_eq z),(ht.add hr).deriv,map_add,map_smul,inc_read]
  rfl

lemma velocity [CompactSpace (↥(closure g.Ω))] (δ : ℝ) :
    J g.Ω (deriv (value d h I) δ) =
      includeC (Wall.domain d.geo) (deriv (curve d h I) δ) := by
  have hx := (J g.Ω).hasFDerivAt.comp_hasDerivAt δ
    ((value_reg z).differentiable (by simp) δ).hasDerivAt
  have hy := (includeC (Wall.domain d.geo)).hasFDerivAt.comp_hasDerivAt δ
    ((curve_reg z).differentiable (by simp) δ).hasDerivAt
  rw [show ⇑(J g.Ω) ∘ value d h I =
    ⇑(includeC (Wall.domain d.geo)) ∘ curve d h I from funext (mass_eq z)] at hx
  exact hx.unique hy

lemma value_velocity (δ : ℝ) : J g.Ω (deriv (value d h I) δ) = tangent d h I δ := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  rw [velocity z,tangent_eq z]

omit z in
lemma exchange {S : Set Pt} (D : Wall.Domain S) (a b c : Space S) :
    ⟪includeC D (a*b),includeC D c⟫ = ⟪includeC D (a*c),includeC D b⟫ := by
  rw [inner_eq (product D a b) (inc_ae D c),inner_eq (product D a c) (inc_ae D b)]
  simp only [Pi.mul_apply,mul_right_comm _ (Wall.extend b _) (Wall.extend c _)]

end Tangential.WaveEnergy
