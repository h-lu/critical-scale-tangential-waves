module
public import Proofs.CapLimit.Rotation

/-! The momentum of each bounded frozen mode is its initial time derivative, including at zero action. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open PhaseInterior PhaseSection PhaseBracket PhaseFlux
open PhaseDecay hiding wave

open CylColumns PhaseGraph

lemma no_twist (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (hz : I = 0 ∨ Z.1 = 0)
    (y α s : ℝ) :
    fderiv ℝ (PhaseScale.rate g c) (atAngle 1 y I α) (arm Z α) *
      theta (d.coeff.u 0) (atAngle 1 y I α) s = 0 := by
  rcases hi.1.eq_or_lt with h|h
  · subst I
    simp [atAngle,polar,theta_zero]
  have hp := (zone_patch d (CapEmbed.disk hi y α)).1
  have hh := angular_zero (PhaseScale.rate_basic d.act d.geo) hp
  rw [show ((1,y,polar I α) : Point) = atAngle 1 y I α from rfl,
    CylColumns.tangent,map_smul,smul_eq_mul] at hh
  have ht := (mul_eq_zero.mp hh).resolve_left (show √(2*I) ≠ 0 by positivity)
  have he : arm Z α = Z.2 • arm et α := by
    ext <;> simp [arm,phaseDir,spin,et,hz.resolve_left h.ne'] <;> ring
  rw [he,map_smul,ht,smul_zero,zero_mul]

lemma leading_momentum (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (hz : I = 0 ∨ Z.1 = 0)
    (y α s : ℝ) :
    step (arm Z α) (d.coeff.v 0) (atAngle 1 y I α) s =
      g.Kpath c (1,y,I) * step (arm Z α) (theta (d.coeff.u 0)) (atAngle 1 y I α) s := by
  let p := atAngle 1 y I α
  have hp : p ∈ PhasePath.band g c := (zone_patch d (CapEmbed.disk hi y α)).1
  have hd := ((PhaseScale.rate_basic d.act d.geo).smooth _ hp).differentiableAt (by simp)
  have hu := (angular_family (d.coeff.regular d.act d.geo 0).family).param.base.diff hp s
  have h₁ : d.coeff.v 0 = scalar (PhaseScale.rate g c) * theta (d.coeff.u 0) := by
    rw [d.coeff.expansion.momentum,d.coeff.expansion.profile,PhaseStep.first]
  have h₂ : PhaseScale.rate g c p = g.Kpath c (1,y,I) := by
    rw [PhaseScale.rate_eq hp]
    simp only [p,PhaseScale.principal,atAngle,PhaseDisk.act_eq hi.1]
  rw [h₁]
  change fderiv ℝ (PhaseScale.rate g c * fun x => theta (d.coeff.u 0) x s) p (arm Z α) = _
  rw [(hd.hasFDerivAt.mul hu.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,h₂,step]
  have he := no_twist d hi hz y α s
  change fderiv ℝ _ p (arm Z α) * _ = (0:ℝ) at he
  unfold p at *
  linear_combination he

lemma cauchy_lead (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀) (hz : I = 0 ∨ Z.1 = 0)
    (y α : ℝ) :
    cauchy (CylNear.leadE d 1 y I α Z) = lead d (1,y,polar I α) (arm Z α) := by
  apply Prod.ext
  · funext r
    simp only [cauchy,leading_step d hi,mul_zero,zero_add]
    rfl
  funext r
  exact (angular_d d hi y α Z r).trans (leading_momentum d hi hz y α r).symm

end Tangential.CapSample
