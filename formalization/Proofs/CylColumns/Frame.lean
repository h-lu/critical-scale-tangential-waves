module
public import Proofs.CylPath.Spectrum

/-! A normalized moving frame, including the collapsed orbit at action zero. -/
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


def er : Pt := (1,0)
def et : Pt := (0,1)
def arm (v : Pt) (α : ℝ) := phaseDir (spin α v)
def atAngle (ρ y I α : ℝ) : Point := (ρ,y,polar I α)
def orbit (d : Built g c A I₀) (h ρ I δ t : ℝ) :=
  atAngle ρ (h*t) I (phase d h ρ I δ t)
def twist (d : Built g c A I₀) (h ρ I t : ℝ) :=
  2*I*freqDer (d.K h) (ρ,h*t,I)

lemma arm_r (α : ℝ) : arm er α = (0,0,cos α,sin α) := by
  simp [arm,phaseDir,spin,er]
lemma arm_t (α : ℝ) : arm et α = (0,0,-sin α,cos α) := by
  simp [arm,phaseDir,spin,et]
lemma arm_per (v : Pt) : Function.Periodic (arm v) tau :=
  fun t => by simp only [arm,phaseDir,spin,tau,cos_add_two_pi,sin_add_two_pi]

lemma arm_deriv (v : Pt) (α : ℝ) : HasDerivAt (arm v) (vector (arm v α)) α :=
  (hasDerivAt_const α _).prodMk ((hasDerivAt_const α _).prodMk (rotation_deriv v α))

lemma polar_deriv (I α : ℝ) : HasDerivAt (polar I) (rot (polar I α)) α := by
  have he : revolution (polar I 0) = polar I := by
    funext t
    rw [revolution,spin_polar,add_zero]
  simpa only [he] using rotation_deriv (polar I 0) α

lemma tangent (ρ y I α : ℝ) : vector (atAngle ρ y I α) = √(2*I) • arm et α := by
  simp [arm_t,vector,rot,atAngle,polar]

lemma at_zone (hr : ρ ∈ Icc (0:ℝ) 1) (hi : I ∈ Icc 0 I₀) (y α : ℝ) :
    atAngle ρ y I α ∈ zone I₀ := ⟨hr,(PhaseDisk.act_eq hi.1 α).trans_le hi.2⟩

lemma in_patch (u : CylPath.Path d h ρ I) (δ t : ℝ) :
    orbit d h ρ I δ t ∈ PhaseInterior.patch g c := zone_patch d (at_zone u.slope u.act _ _)

lemma freq_eq (d : Built g c A I₀) (hi : 0 ≤ I) (h ρ y α : ℝ) :
    freq d h (atAngle ρ y I α) = CylPath.rate d h ρ I y := by
  simp only [freq,Function.comp_apply,atAngle,toSpeed,PhaseScalar.level,PhaseDisk.act_eq hi,CylPath.rate]

lemma orbit_d (u : CylPath.Path d h ρ I) (δ t : ℝ) :
    HasDerivAt (orbit d h ρ I δ) (direction d h (orbit d h ρ I δ t)) t := by
  have he := (hasDerivAt_const t ρ).prodMk (((hasDerivAt_id' t).const_mul h).prodMk
    ((polar_deriv I _).scomp t (u.derivative δ t)))
  have hv (α : ℝ) : direction d h (atAngle ρ (h*t) I α) =
      (0,h,CylPath.rate d h ρ I (h*t) • rot (polar I α)) := by
    rw [direction,PhaseBracket.speed,freq_eq d u.act.1]
    simp [slow,vector,atAngle]
  rw [show orbit d h ρ I δ t = atAngle ρ (h*t) I (phase d h ρ I δ t) from rfl,hv]
  rw [mul_one] at he
  exact he

lemma rotating (u : CylPath.Path d h ρ I) (v : Pt) (δ t : ℝ) :
    HasDerivAt (fun r => arm v (phase d h ρ I δ r))
      (CylPath.rate d h ρ I (h*t) • vector (arm v (phase d h ρ I δ t))) t :=
  (arm_deriv v _).scomp t (u.derivative δ t)

lemma action_dir (v : Pt) (I α : ℝ) :
    HasDerivAt (fun r : ℝ => action (polar I α + r • spin α v)) (√(2*I)*v.1) 0 := by
  have hx := ((hasDerivAt_id' (0:ℝ)).const_mul (spin α v).1).const_add (polar I α).1
  have hy := ((hasDerivAt_id' (0:ℝ)).const_mul (spin α v).2).const_add (polar I α).2
  have he := (((hx.fun_mul hx).add (hy.fun_mul hy)).div_const (2:ℝ))
  convert he using 1
  · funext r
    simp only [action,dot2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Pi.add_apply,mul_comm r]
  simp only [polar,spin,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,add_zero]
  linear_combination -√(2*I)*v.1 * cos_sq_add_sin_sq α

end Tangential.CylColumns
