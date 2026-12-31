module
public import Proofs.Cubic.Coefficients

/-! Parseval in the normal mass space gives the quantitative cubic
coefficient for a common choice of the two inhomogeneous solutions. -/
public noncomputable section
namespace Tangential.Cells.Lines
open MeasureTheory LineForm
open scoped RealInnerProductSpace
variable {c : Cells} (hc : c.Lines)
include hc

lemma resolvent_bound {A : LineForm.Weight} {d : ℝ} {u v : graph A}
    (hA : ∀ s, |s| ≤ A s^2) (hd : ∀ s, 1+A s^2 = 2*c.lower s+d)
    (h₀ : Resolves u (d-0*c.a) hc.sqVec) (h₄ : Resolves v (d-4*c.a) hc.sqVec) :
    29*c.q₀^2/(48*c.a) ≤ c.cubic (rep u) (rep v) := by
  obtain ⟨s,b,κ,z,hj,he,_⟩ := basis hA
  have hsum := b.hasSum_inner_mul_inner
  have hle : c.a*(2*⟪J A u,hc.sqVec⟫+⟪J A v,hc.sqVec⟫) ≤
      11/3*⟪hc.sqVec,hc.sqVec⟫ - 16/3*c.q₀^2*⟪hc.phiVec,hc.phiVec⟫ := by
    refine hasSum_le (fun i => ?_)
      ((((hsum (J A u) hc.sqVec).mul_left 2).add (hsum (J A v) hc.sqVec)).mul_left c.a)
      (((hsum hc.sqVec hc.sqVec).mul_left (11/3)).sub
        ((hsum hc.phiVec hc.phiVec).mul_left (16/3*c.q₀^2)))
    have hh := hc.normal_coeff_bound hd h₀ h₄ (he i)
      (by rw [hj]; exact b.orthonormal.1 _)
    rw [hj] at hh
    linarith only [hh]
  have hp : ⟪hc.phiVec,hc.phiVec⟫ = 1 := by
    rw [inner_ae hc.phiVec_ae hc.phiVec_ae]
    simpa only [sq] using hc.lower_mode.2.1
  have hf : ⟪hc.sqVec,hc.sqVec⟫ ≤ 9*c.q₀^2/8 := by
    rw [inner_ae hc.sqVec_ae hc.sqVec_ae]
    simpa only [← pow_add] using! hc.fourth_bound
  rw [hp,inner_ae (rep_ae u) hc.sqVec_ae,inner_ae (rep_ae v) hc.sqVec_ae] at hle
  rw [div_le_iff₀ (mul_pos (by norm_num) hc.a_pos),cubic,coupling,coupling]
  linarith only [hle,hf]

theorem cubic_bound : ∃ Z₀ Z₄, c.ZEquation 0 Z₀ ∧ c.ZEquation 4 Z₄ ∧
    0 < 29*c.q₀^2/(48*c.a) ∧ 29*c.q₀^2/(48*c.a) ≤ c.cubic Z₀ Z₄ := by
  obtain ⟨A,d,hA,hd⟩ := weight_exists hc.lower_confines
  obtain ⟨u,hu⟩ := resolve hc hA hd (Or.inl rfl) hc.sqVec
  obtain ⟨v,hv⟩ := resolve hc hA hd (Or.inr rfl) hc.sqVec
  have ha := hc.a_pos
  have hq := hc.q₀_pos
  exact ⟨rep u,rep v,hu.zEquation hc hd,hv.zEquation hc hd,by positivity,
    hc.resolvent_bound hA hd hu hv⟩

end Tangential.Cells.Lines
