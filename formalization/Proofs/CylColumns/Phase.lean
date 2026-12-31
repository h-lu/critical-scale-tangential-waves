module
public import Proofs.CylColumns.Profiles

/-! The actual normalized phase vector and its strong divergence equation. -/
@[expose] public noncomputable section
namespace Tangential.CylColumns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open PhaseDecay hiding wave
open PhasePath PhaseOrbit PhaseGraph PhaseFlux PhaseInterior PhaseUpper PhaseSection

variable {p q : Point} {u : Data} {v : Pt} {α : ℝ}


lemma dir_t (I α : ℝ) : (0,0,0,rot (polar I α)) = √(2*I) • dir et α := by
  simp [dir,PhaseSection.insert,arm_t,rot,polar]

lemma long_psi (z : CylPath.Path d h ρ I) (hi : 0 < I) (δ : ℝ) :
    d.approx.longPsi h ρ I δ = E d h ρ I δ et := by
  rw [col_E z]
  funext x
  rw [Approximation.longPsi,Tangential.angular]
  change fderiv ℝ (d.W h) _ (0,0,0,rot (polar I (phase d h ρ I δ x.2))) / _ = _
  rw [dir_t,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (mul_pos two_pos hi)).ne']
  rfl

lemma phase_d (z : CylPath.Path d h ρ I) (δ : ℝ) (x : Pt) :
    HasDerivAt (fun r => CylPath.wave d h ρ I r x)
      (√(2*I) * E d h ρ I δ et x) δ := by
  have hf : DifferentiableAt ℝ (d.W h) (d.approx.longPoint h ρ I δ x) :=
    (d.profile.smooth 0 z.pos (z.point δ x)).differentiableAt (by simp)
  have ht : HasDerivAt (fun r => phase d h ρ I r x.2) 1 δ :=
    (hasDerivAt_id' δ).const_add _
  have hp := (polar_deriv I _).scomp δ ht
  rw [one_smul] at hp
  have hu : HasDerivAt (fun r => d.approx.longPoint h ρ I r x)
      (0,0,0,rot (polar I (phase d h ρ I δ x.2))) δ :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk hp))
  rw [dir_t] at hu
  have he := hf.hasFDerivAt.comp_hasDerivAt _ hu
  rw [map_smul,smul_eq_mul] at he
  rw [col_E z]
  exact he

lemma phase_flux (z : CylPath.Path d h ρ I) (δ : ℝ) :
    (met d h ρ)⁻¹ * dy (E d h ρ I δ et) = J d h ρ I δ et := by
  funext x
  have hm : 1/2 ≤ met d h ρ x := z.valid.2.2.2 _ (by
    change |ρ| ≤ 2
    rw [abs_of_nonneg z.slope.1]
    exact z.slope.2.trans (by norm_num))
  have hn : met d h ρ x ≠ 0 := by linarith
  rw [Pi.mul_apply,Pi.inv_apply,value_d z]
  simp only [show et.1 = 0 from rfl,mul_zero,zero_mul,sub_zero,inv_mul_cancel_left₀ hn]

lemma phase_operator (z : CylPath.Path d h ρ I) (hd : Regular d h)
    (S : CylForm.System c (g.ell/h) (met d h ρ) (pot d h ρ I δ)) :
    S.L (E d h ρ I δ et) =
      error d h ρ I δ et + S.offset • (met d h ρ * E d h ρ I δ et) := by
  funext x
  rw [CylForm.System.L,phase_flux z]
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    CylForm.System.Z,momentum_d z hd,show et.1 = 0 from rfl]
  ring

lemma wronskian (d : Built g c A I₀) (h ρ I : ℝ) (δ t s : ℝ) :
    E d h ρ I δ er (s,t) * J d h ρ I δ et (s,t) -
      J d h ρ I δ er (s,t) * E d h ρ I δ et (s,t) =
      PhaseBracket.bracket (pos d h) (mom d h) (orbit d h ρ I δ t) s := by
  let α := phase d h ρ I δ t
  let p := orbit d h ρ I δ t
  have he (u : Data) :
      carried d h ρ I δ u er (s,t) = cos α * step PhaseBracket.ex u p s +
        sin α * step PhaseBracket.ey u p s := by
    rw [carried,PhaseBracket.project _ _ rfl rfl,arm_r]
  have ht (u : Data) :
      carried d h ρ I δ u et (s,t) = -sin α * step PhaseBracket.ex u p s +
        cos α * step PhaseBracket.ey u p s := by
    rw [carried,PhaseBracket.project _ _ rfl rfl,arm_t]
  rw [E,J,he,he,ht,ht,PhaseBracket.value]
  change _ = step _ _ p s * step _ _ p s - step _ _ p s * step _ _ p s
  linear_combination (step PhaseBracket.ex (pos d h) p s * step PhaseBracket.ey (mom d h) p s -
    step PhaseBracket.ey (pos d h) p s * step PhaseBracket.ex (mom d h) p s) *
    cos_sq_add_sin_sq α

end Tangential.CylColumns
