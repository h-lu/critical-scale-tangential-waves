module
public import Proofs.CapLimit.Area

/-! Differentiating a moving direction along a frozen orbit at all actions. -/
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

set_option maxHeartbeats 600000 in
lemma arm_diff {U : Set Point} {u : Data} (hu : Family U u)
    (hp : atAngle 1 y I α ∈ U) (Z : Pt) (s : ℝ) :
    HasDerivAt (fun θ => step (arm Z θ) u (atAngle 1 y I θ) s)
      (step (arm Z α) (theta u) (atAngle 1 y I α) s) α := by
  let f := fun p => u p s
  let L := fderiv ℝ f
  let p := atAngle 1 y I α
  let q := arm Z α
  have ht : HasDerivAt (atAngle 1 y I) (vector p) α :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (polar_deriv I α))
  have hf : ContDiffAt ℝ ∞ f p := hu.param.base.smooth _ hp s
  have hd : DifferentiableAt ℝ L p := (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt α ht).clm_apply (arm_deriv Z α)
  have hc : vary vector (step q u) p s = fderiv ℝ L p (vector p) q := by
    change fderiv ℝ (fun x => L x q) p (vector p) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      fderiv_const_apply,zero_apply,map_zero,zero_add]
  have hv : HasFDerivAt vector PhaseLaw.angularMap p := PhaseLaw.angularMap.hasFDerivAt
  change HasDerivAt _ (step q (vary vector u) (atAngle 1 y I α) s) α
  rw [PhaseBracket.commute hu hp hv.differentiableAt,hc,hv.fderiv]
  exact he

lemma leading_step (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (y Iphase : ℝ) (Z : Pt) (x : Pt) :
    CylNear.leadE d 1 y I Iphase Z x =
      step (arm Z (g.Kpath c (1,y,I)*x.2+Iphase)) (d.coeff.u 0)
        (atAngle 1 y I (g.Kpath c (1,y,I)*x.2+Iphase)) x.1 :=
  (step_write (d.coeff.regular d.act d.geo 0).family
    (zone_patch d (CapEmbed.disk hi y _)).1 _ x.1).symm

lemma angular_d (d : Built g c A I₀) (hi : I ∈ Icc 0 I₀)
    (y α : ℝ) (Z : Pt) (s : ℝ) :
    dy (CylNear.leadE d 1 y I α Z) (s,0) =
      g.Kpath c (1,y,I) * step (arm Z α) (theta (d.coeff.u 0)) (atAngle 1 y I α) s := by
  have he := arm_diff (d.coeff.regular d.act d.geo 0).family
    (y:=y) (I:=I) (α:=g.Kpath c (1,y,I)*0+α) (zone_patch d (CapEmbed.disk hi y _)).1 Z s
  have ht := he.comp 0 (((hasDerivAt_id' (0:ℝ)).const_mul (g.Kpath c (1,y,I))).add_const α)
  rw [dy]
  simp_rw [leading_step d hi]
  simpa only [one_mul,zero_mul,mul_one,mul_zero,zero_add,Function.comp_def,mul_comm] using ht.deriv

end Tangential.CapSample
