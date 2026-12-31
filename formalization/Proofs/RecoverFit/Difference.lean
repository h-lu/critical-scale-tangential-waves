module
public import Proofs.RecoverFit.Bound

/-! The exact nonlinear difference equation, with its phase multiplier and homogeneous section condition. -/
@[expose] public noncomputable section
namespace Tangential.RecoverFit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CylPath WaveTrial WaveParam Wall WaveOps WaveEquation RecoverOrbit 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {B C D K L M R e ε η I₁ I₂ α β μ q m : ℝ} {f u v F G : Field}
  {U V W X Y Z₁ : H g.Ω} {w : Coord g.Ω} {i j : ℕ} {b₀ : Waves}

def multiplier (d : Built g c A I₀) (h I δ : ℝ) (f : Field) :=
  (f-trial d h I δ) + WaveParam.correction d h I δ

lemma multiplier_cont (z : Data d h I n) (δ : ℝ) (hf : ContinuousOn f g.closed) :
    ContinuousOn (multiplier d h I δ f) g.closed :=
  (hf.sub (test z.toCircuit δ).1.continuous.continuousOn).add (WaveEquation.continuous d h I δ)

lemma equation (z : Data d h I n) (hf : g.DeficitSolution A h f) (δ : ℝ) :
    let v := f - corrected d h I δ
    ∀ x ∈ g.Ω, -(h^2)*lap v x + potential d h I δ x*v x -
      (-coefficient d h I δ)*psi d h I δ x = (v*multiplier d h I δ f) x := by
  intro v x hx
  have hc := classical_of_smooth (z.corrected_reg δ)
  have ht := z.residual δ hx
  have hu := hf.2.2.2 x hx
  rw [Geometry.residual,Pi.smul_apply,smul_eq_mul] at ht
  rw [Geometry.residual] at hu
  have he : multiplier d h I δ f x = f x + corrected d h I δ x - 2*trial d h I δ x := by
    simp only [multiplier,corrected,Pi.add_apply,Pi.sub_apply]
    ring
  unfold v
  rw [lap_sub (hf.2.1.2.contDiffAt (d.geo.isOpen.mem_nhds hx))
    (hc.2.contDiffAt (d.geo.isOpen.mem_nhds hx)),Pi.mul_apply,he,Pi.sub_apply,
    physical_eq d z.pos]
  linear_combination hu - ht

lemma phase_condition (z : Data d h I n) (hf : ContinuousOn f g.closed)
    (ho : ⟪direction d h I δ,embed d (f-trial d h I δ)⟫ = 0) :
    ⟪direction d h I δ,embed d (f-corrected d h I δ)⟫ = 0 := by
  rw [corrected,← sub_sub,embed_sub d (hf.sub (test z.toCircuit δ).1.continuous.continuousOn)
    (WaveEquation.continuous d h I δ),inner_sub_right,ho,real_inner_comm,
    inner_eq (embed_ae d (WaveEquation.continuous d h I δ)) (direction_ae z.toCircuit δ),
    z.ortho,sub_zero]

lemma mass_bound (z : Data d h I n) (hf : ContinuousOn f g.closed)
    (ha : ‖embed d (f-trial d h I δ)‖ ≤ e)
    (hb : ‖massOf g.Ω (answer d h I δ)‖ ≤ e) :
    ‖embed d (multiplier d h I δ f)‖ ≤ 2*e := by
  have he : embed d (multiplier d h I δ f) =
      embed d (f-trial d h I δ) + massOf g.Ω (answer d h I δ) := by
    refine Lp.ext ((embed_ae d (multiplier_cont z δ hf)).trans ?_)
    exact ((Lp.coeFn_add ..).trans ((embed_ae d
      (hf.sub (test z.toCircuit δ).1.continuous.continuousOn)).add
      (WaveEquation.represents d h I δ))).symm
  rw [he,two_mul]
  exact (norm_add_le ..).trans (add_le_add ha hb)

end Tangential.RecoverFit
