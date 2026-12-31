module
public import Proofs.CylColumns.Frame

/-! The derivative of either transported column in the rotating frame. -/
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


lemma dir_line {f : Point → ℝ} (hf : DifferentiableAt ℝ f p) (q : Point) :
    HasDerivAt (fun r : ℝ => f (p+r • q)) (fderiv ℝ f p q) 0 := by
  have hd : HasDerivAt (fun r : ℝ => p+r • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add p
  have he := (show DifferentiableAt ℝ f (p+(0:ℝ) • q) by simpa using hf).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [zero_smul,add_zero] at he
  exact he

lemma freq_dir (u : CylPath.Path d h ρ I) (v : Pt) (y α : ℝ) :
    fderiv ℝ (freq d h) (atAngle ρ y I α) (arm v α) =
      freqDer (d.K h) (ρ,y,I) * (√(2*I)*v.1) := by
  have hp := zone_patch d (at_zone u.slope u.act y α)
  have hk := ((invariant d u.valid).smooth _ hp).differentiableAt (by simp)
  let k := fun J => d.K h (ρ,y,J)
  have hd : DifferentiableAt ℝ k I :=
    ((d.speed.smooth 0 u.pos (show (ρ,y,I) ∈ kRange I₀ from
      ⟨u.slope,u.act⟩)).differentiableAt (by simp)).comp I (f:=fun J => (ρ,y,J)) (by fun_prop)
  have he := action_dir v I α
  have hz : action (polar I α + (0:ℝ) • spin α v) = I := by
    rw [zero_smul,add_zero,PhaseDisk.act_eq u.act.1]
  have hj := ((show DifferentiableAt ℝ k (action (polar I α + (0:ℝ) • spin α v)) by
    rwa [hz]).hasDerivAt.comp 0 he)
  rw [hz] at hj
  apply (dir_line hk (arm v α)).unique
  convert hj using 1
  · funext z
    simp [freq,toSpeed,PhaseScalar.level,atAngle,arm,phaseDir,k]
  · rfl

lemma velocity_dir (u : CylPath.Path d h ρ I) (v : Pt) (δ t : ℝ) :
    let p := orbit d h ρ I δ t
    let α := phase d h ρ I δ t
    fderiv ℝ (direction d h) p (arm v α) =
      CylPath.rate d h ρ I (h*t) • vector (arm v α) +
        (twist d h ρ I t * v.1) • arm et α := by
  dsimp only [orbit]
  have hk := ((invariant d u.valid).smooth _ (in_patch u δ t)).differentiableAt (by simp)
  unfold orbit at hk
  rw [direction,PhaseBracket.derivative hk,freq_eq d u.act.1,freq_dir u,tangent,smul_smul]
  congr 2
  unfold twist
  linear_combination freqDer (d.K h) (ρ,h*t,I) * v.1 *
    Real.sq_sqrt (mul_nonneg zero_le_two u.act.1)

def carried (d : Built g c A I₀) (h ρ I δ : ℝ) (u : Data) (v : Pt) : Field :=
  fun x => step (arm v (phase d h ρ I δ x.2)) u (orbit d h ρ I δ x.2) x.1

set_option maxHeartbeats 600000 in
lemma derivative (z : CylPath.Path d h ρ I) (hu : Family (PhaseInterior.patch g c) u)
    (v : Pt) (δ s t : ℝ) :
    HasDerivAt (fun t => carried d h ρ I δ u v (s,t))
      (carried d h ρ I δ (vary (direction d h) u) v (s,t) -
        twist d h ρ I t * v.1 * carried d h ρ I δ u et (s,t)) t := by
  let f := fun p => u p s
  let F := fderiv ℝ f
  let p := orbit d h ρ I δ t
  let V := direction d h
  let q := arm v (phase d h ρ I δ t)
  have hp := in_patch z δ t
  have hf : ContDiffAt ℝ ∞ f p := hu.param.base.smooth _ hp s
  have hd : DifferentiableAt ℝ F p := (hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt t (orbit_d z δ t)).clm_apply (rotating z v δ t)
  have hv : DifferentiableAt ℝ V p := (regular_speed d z.valid _ hp).differentiableAt (by simp)
  have hc : vary V (step q u) p s = fderiv ℝ F p (V p) q := by
    change fderiv ℝ (fun x => F x q) p (V p) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      fderiv_const_apply,zero_apply,map_zero,zero_add]
  let q₂ := arm et (phase d h ρ I δ t)
  let b := CylPath.rate d h ρ I (h*t) • vector q
  have hq : fderiv ℝ V p q = b + (twist d h ρ I t * v.1) • q₂ := velocity_dir z v δ t
  change HasDerivAt _ (step q (vary V u) p s - twist d h ρ I t * v.1 * F p q₂) t
  have H : step q (vary V u) p s - twist d h ρ I t * v.1 * F p q₂ =
      fderiv ℝ F p (V p) q + F p b := by
    rw [PhaseBracket.commute hu hp hv,hc,hq]
    change _ + F p (b + _ • q₂) - _ = _
    rw [map_add,map_smul _ (twist d h ρ I t * v.1),smul_eq_mul,← add_assoc,add_sub_cancel_right]
  rw [H]
  exact he

end Tangential.CylColumns
