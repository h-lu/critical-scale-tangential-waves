module
public import Proofs.PowerAxis.Frame

/-! Exact rescaling factors of the zeroth and first order scalar terms. -/
@[expose] public noncomputable section
namespace Tangential.PowerAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm PowerWindow PowerSlice TubeMeasure Deformation ModeIntegral
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

variable {a d : ℝ} {r w v : Field}

variable {z : ℝ} {F H₀ : Solutions} {H : Steps}

variable {e : Focus g c}


open ModeScale

def beta (e : Focus g c) (n : ℕ) : Line := fun z =>
  e.ρ^2 * proj (speed e n) (frame e n) z

def alpha (e : Focus g c) (n : ℕ) : Line := fun z =>
  e.ρ^2 * proj (acting e n) (frame e n) z + (e.C+1)*proj (high e n) (frame e n) z

lemma normalized (hρ : 0 < ρ) : ρ*(√ρ)⁻¹ = √ρ := by
  rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr hρ).ne',← sq,sq_sqrt hρ.le]

lemma scaled_pair (b : Reflection.Setup g h R) (hρ : 0 < ρ)
    (hr : TubeLap.Profile g h r) (y z k : ℝ) :
    ModeScale.scalar g ρ h y ((k*√ρ)⁻¹ • pull ρ h y r) (axis ρ h y R) z =
      k⁻¹ * g.sectionPair h R r (atLine ρ h y z) := by
  have hl (p : Pt) (_ : slot ρ h y p ∈ cover g h) :
      axis ρ h y R p = (√ρ)⁻¹ * R (slot ρ h y p) := rfl
  rw [scalar_pull b hr hρ y _ hl,mul_inv,
    ← mul_assoc ρ,mul_right_comm ρ,normalized hρ,mul_right_comm (√ρ),
    mul_inv_cancel₀ (sqrt_pos.mpr hρ).ne',one_mul]

lemma beta_eq (e : Focus g c) (n : ℕ) (z : ℝ) :
    beta e n z = e.ρ * LevelPower.drift g (e.H n) (e.F n)
      (atLine e.ρ (e.H n) (e.L n) z) := by
  let b := e.data.setup n
  have h : proj (speed e n) (frame e n) z = _ :=
    scaled_pair b e.pos ((TubeLap.base b).velocity b) (e.L n) z e.ρ
  rw [beta,h,← mul_assoc,sq,mul_assoc e.ρ,mul_inv_cancel₀ e.pos.ne',mul_one]
  rfl

lemma high_pair (e : Focus g c) (n : ℕ) (z : ℝ) :
    proj (high e n) (frame e n) z =
      g.sectionPair (e.H n) (e.F n) (LevelPure.weight g (e.H n) (e.F n))
        (atLine e.ρ (e.H n) (e.L n) z) := by
  have h := scaled_pair (e.data.setup n) e.pos (LevelPure.profile (e.data.setup n)) (e.L n) z 1
  rw [one_mul,inv_one,one_mul] at h
  rw [high_eq]
  exact h

end Tangential.PowerAxis
