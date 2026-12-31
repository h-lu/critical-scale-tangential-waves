module
public import Proofs.WaveEquation.Derivatives

/-! Nondegenerate tangency of the corrected circle to the prescribed phase field. -/
@[expose] public noncomputable section
namespace Tangential.WaveEquation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def tangent (d : Built g c A I₀) (h I δ : ℝ) : H g.Ω :=
  √(2*I) • direction d h I δ + massOf g.Ω (deriv (answer d h I) δ)

def AlongPhase (d : Built g c A I₀) (h I δ : ℝ) :=
  (∫ x in g.Ω, unitPhase d h I δ x * phaseDeriv (corrected d h I) δ x)

lemma point_has (hs : Solved d h I) (x : Pt) (δ : ℝ) :
    HasDerivAt (fun t => WaveParam.correction d h I t x) (phaseDeriv (WaveParam.correction d h I) δ x) δ := by
  refine DifferentiableAt.hasDerivAt ?_
  by_cases hx : x ∈ closure g.Ω
  · let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
    let ev : Wall.Space g.Ω →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨x,hx⟩
    have he : (fun t => WaveParam.correction d h I t x) =
        ev ∘ (readC (Wall.domain d.geo) ∘ answer d h I) :=
      funext fun _ => Wall.extend_apply _ hx
    rw [he]
    exact (ev.contDiff.comp ((readC _).contDiff.comp hs.1)).differentiable (by simp) _
  simp only [WaveParam.correction,Wall.extend,hx,dite_false]
  exact differentiableAt_const _

namespace Data
variable (z : Data d h I n)
include z

lemma tangent_ae (δ : ℝ) :
    ⇑(tangent d h I δ) =ᵐ[Wall.μ g.Ω] phaseDeriv (corrected d h I) δ := by
  have he := jet_ae z.solved 1 δ
  rw [iteratedDeriv_one,WaveResidual.jet_one] at he
  apply (Lp.coeFn_add ..).trans
  have hf := (Lp.coeFn_smul (√(2*I)) (direction d h I δ)).trans
    ((direction_ae z.toCircuit δ).const_smul _)
  apply (hf.add he).trans
  exact Eventually.of_forall fun x =>
    ((phase_derivative z.toCircuit δ x).add (point_has z.solved x δ)).deriv.symm

lemma unit_ae (δ : ℝ) :
    ⇑((length d h I δ)⁻¹ • direction d h I δ) =ᵐ[Wall.μ g.Ω] unitPhase d h I δ :=
  (Lp.coeFn_smul ..).trans ((direction_ae z.toCircuit δ).const_smul _)

lemma factor (δ : ℝ) :
    AlongPhase d h I δ = (length d h I δ)⁻¹ *
      ⟪direction d h I δ,tangent d h I δ⟫ := by
  rw [AlongPhase,← inner_eq (z.unit_ae δ) (z.tangent_ae δ),real_inner_smul_left]

lemma positive (δ : ℝ) (hs : ‖massOf g.Ω (deriv (answer d h I) δ)‖ <
    √(2*I)*length d h I δ) : 0 < AlongPhase d h I δ := by
  rw [z.factor]
  refine mul_pos (inv_pos.mpr (z.length_pos δ)) ?_
  rw [← z.direction_norm] at hs
  have hp := z.length_pos δ
  rw [← z.direction_norm] at hp
  rw [tangent,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hc := abs_real_inner_le_norm (direction d h I δ)
    (massOf g.Ω (deriv (answer d h I) δ))
  linarith only [(abs_le.mp hc).1,mul_lt_mul_of_pos_left hs hp]

end Data

lemma positive (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      0 < AlongPhase d h I δ := by
  obtain ⟨a,ha,hb⟩ := WaveQuasi.mass d
  obtain ⟨C,hC,hf⟩ := mass_jets d hP 1 (P+1+1) (by positivity)
  filter_upwards [hb,data d hP,Wall.Jet.small_one,Wall.small_iff.mp hf,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < 1/C by positivity))]
    with h hm hz hh hu hs ht I n z hi δ
  have v := hz I n z hi
  have hl : h ≤ length d h I δ := le_of_sq_le_sq (by
    rw [v.length_sq,sq]
    exact (mul_le_mul_of_nonneg_right (show h ≤ a from le_of_lt hs) hh.1.le).trans
      (hm I n z δ)) (v.length_pos δ).le
  have he := hu I n z hi δ
  rw [iteratedDeriv_one,Real.rpow_add z.pos,Real.rpow_add z.pos,Real.rpow_one] at he
  apply v.positive
  apply lt_of_le_of_lt he
  apply lt_of_lt_of_le _ (mul_le_mul (radius hh hP hi) hl hh.1.le (sqrt_nonneg _))
  have hc := (lt_div_iff₀' hC).mp ht
  linarith only [mul_lt_mul_of_pos_right hc (mul_pos (Real.rpow_pos_of_pos z.pos P) z.pos)]

end Tangential.WaveEquation
