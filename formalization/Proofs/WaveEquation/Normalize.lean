module
public import Proofs.WaveEquation.Classical

/-! Identification of the frozen normalized phase and Lagrange multiplier. -/
@[expose] public noncomputable section
namespace Tangential.WaveEquation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def length (d : Built g c A I₀) (h I δ : ℝ) := l2Norm g.Ω (psi d h I δ)
def unitPhase (d : Built g c A I₀) (h I δ : ℝ) := (length d h I δ)⁻¹ • psi d h I δ
def scalar (d : Built g c A I₀) (h I δ : ℝ) := coefficient d h I δ * length d h I δ

lemma error_eq (d : Built g c A I₀) (h : ℝ) (n : ℕ) (I : ℝ) :
    (waves d).error h n I = WaveParam.correction d h I := by
  funext δ
  exact add_sub_cancel_left (trial d h I δ) (WaveParam.correction d h I δ)

lemma state_eq (d : Built g c A I₀) (h : ℝ) (n : ℕ) (I δ : ℝ) :
    (waves d).u A h n I δ = Geometry.recover A h (corrected d h I δ) := rfl

namespace Data
variable (z : Data d h I n)
include z

lemma length_pos (δ : ℝ) : 0 < length d h I δ := sqrt_pos.mpr (z.mass δ)

lemma length_sq (δ : ℝ) : length d h I δ ^ 2 = sqMass g.Ω (psi d h I δ) :=
  sq_sqrt (z.mass δ).le

lemma direction_norm (δ : ℝ) : ‖direction d h I δ‖ = length d h I δ := by
  rw [length,l2Norm,← sq_eq (direction_ae z.toCircuit δ),Real.sqrt_sq (norm_nonneg _)]

lemma phase (δ : ℝ) : (waves d).psi h n I δ = psi d h I δ :=
  WaveTrial.psi_eq z.toCircuit z.posI _ δ

lemma unit_eq (δ : ℝ) : (waves d).e g h n I δ = unitPhase d h I δ := by
  rw [Waves.e,z.phase δ]; rfl

lemma unit_sq (δ : ℝ) : sqMass g.Ω (unitPhase d h I δ) = 1 := by
  rw [sqMass,unitPhase]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [integral_const_mul,inv_pow,← sqMass,← z.length_sq,inv_mul_cancel₀
    (sq_pos_of_pos (z.length_pos δ)).ne']

lemma scaled (δ : ℝ) :
    EqOn (g.residual A h (corrected d h I δ)) (scalar d h I δ • unitPhase d h I δ) g.Ω := by
  have he : scalar d h I δ • unitPhase d h I δ = coefficient d h I δ • psi d h I δ := by
    rw [scalar,unitPhase,smul_smul,mul_inv_cancel_right₀ (z.length_pos δ).ne']
  rw [he]
  exact z.residual δ

lemma orthogonal (δ : ℝ) :
    (∫ x in g.Ω, (waves d).error h n I δ x * (waves d).e g h n I δ x) = 0 := by
  rw [error_eq,z.unit_eq]
  simp only [unitPhase,Pi.smul_apply,smul_eq_mul,mul_left_comm (WaveParam.correction d h I δ _)
    ((length d h I δ)⁻¹)]
  rw [integral_const_mul,z.ortho,mul_zero]

lemma multiplier (δ : ℝ) :
    (waves d).multiplierB g A h n I δ = scalar d h I δ := by
  rw [Waves.multiplierB,z.unit_eq]
  change (∫ x in g.Ω, g.residual A h (corrected d h I δ) x * unitPhase d h I δ x) = _
  calc
    _ = ∫ x in g.Ω, scalar d h I δ * unitPhase d h I δ x ^ 2 := by
      refine setIntegral_congr_fun d.geo.isOpen.measurableSet fun x hx => ?_
      rw [z.scaled δ hx,Pi.smul_apply,smul_eq_mul,sq,mul_assoc]
    _ = _ := by rw [integral_const_mul,← sqMass,z.unit_sq,mul_one]

lemma zero_iff (δ : ℝ) :
    (waves d).multiplierB g A h n I δ = 0 ↔ g.DeficitSolution A h (corrected d h I δ) := by
  constructor
  · intro he
    rw [z.multiplier] at he
    refine ⟨z.pos,classical_of_smooth (z.corrected_reg δ),z.neumann δ,fun x hx => ?_⟩
    rw [z.scaled δ hx,he,zero_smul,Pi.zero_apply]
  intro hs
  rw [Waves.multiplierB]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
    change g.residual A h (corrected d h I δ) x * _ = _
    rw [hs.2.2.2 _ hx,zero_mul]

end Data

end Tangential.WaveEquation
