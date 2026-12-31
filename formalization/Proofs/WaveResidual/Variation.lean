module
public import Proofs.WaveResidual.Angles

/-! Commuting a smooth phase variation with the two physical coordinates and the Laplacian. -/
@[expose] public noncomputable section
namespace Tangential.WaveResidual
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {φ : Profile} {Φ : ℝ → Profile}


variable {Y : ℝ → Field}

def Joint (Y : ℝ → Field) := ContDiff ℝ ∞ (Function.uncurry Y)

namespace Joint
variable (hY : Joint Y)
include hY

lemma at_phase (δ : ℝ) : ContDiff ℝ ∞ (Y δ) :=
  ContDiff.comp hY (f:=fun x => (δ,x)) (by fun_prop)

lemma at_point (x : Pt) : ContDiff ℝ ∞ (fun t => Y t x) :=
  ContDiff.comp hY (f:=fun t => (t,x)) (by fun_prop)

lemma first : Joint (fun t => dx (Y t)) := by
  have he : Function.uncurry (fun t => dx (Y t)) =
      fun p => fderiv ℝ (Function.uncurry Y) p (0,1,0) := by
    funext p
    have hd := (ContDiff.differentiable hY (by simp) p).hasFDerivAt
    exact (hd.comp_hasDerivAt (f:=fun r => (p.1,r,p.2.2)) p.2.1 ((hasDerivAt_const _ p.1).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ p.2.2)))).deriv
  rw [Joint,he]
  exact (ContDiff.fderiv_right hY (by simp)).clm_apply contDiff_const

lemma second : Joint (fun t => dy (Y t)) := by
  have he : Function.uncurry (fun t => dy (Y t)) =
      fun p => fderiv ℝ (Function.uncurry Y) p (0,0,1) := by
    funext p
    have hd := (ContDiff.differentiable hY (by simp) p).hasFDerivAt
    exact (hd.comp_hasDerivAt (f:=fun r => (p.1,p.2.1,r)) p.2.2 ((hasDerivAt_const _ p.1).prodMk
      ((hasDerivAt_const _ p.2.1).prodMk (hasDerivAt_id' _)))).deriv
  rw [Joint,he]
  exact (ContDiff.fderiv_right hY (by simp)).clm_apply contDiff_const

lemma next : Joint (phaseDeriv Y) := by
  have he : Function.uncurry (phaseDeriv Y) =
      fun p => fderiv ℝ (Function.uncurry Y) p (1,0) := by
    funext p
    have hd := (ContDiff.differentiable hY (by simp) p).hasFDerivAt
    exact (hd.comp_hasDerivAt (f:=fun r => (r,p.2)) p.1 ((hasDerivAt_id' _).prodMk
      (hasDerivAt_const _ p.2))).deriv
  rw [Joint,he]
  exact (ContDiff.fderiv_right hY (by simp)).clm_apply contDiff_const

lemma has (δ : ℝ) (x : Pt) :
    HasDerivAt (fun t => Y t x) (phaseDeriv Y δ x) δ :=
  ((hY.at_point x).differentiable (by simp) δ).hasDerivAt

lemma commute_x (δ : ℝ) : phaseDeriv (fun t => dx (Y t)) δ = dx (phaseDeriv Y δ) := by
  funext x
  have ht : ContDiff ℝ ∞ (fun p : Pt => Y p.1 (p.2,x.2)) :=
    ContDiff.comp hY (f:=fun p : Pt => (p.1,p.2,x.2)) (by fun_prop)
  exact congrFun (commute (c2 ht)) (δ,x.1)

lemma commute_y (δ : ℝ) : phaseDeriv (fun t => dy (Y t)) δ = dy (phaseDeriv Y δ) := by
  funext x
  have ht : ContDiff ℝ ∞ (fun p : Pt => Y p.1 (x.1,p.2)) :=
    ContDiff.comp hY (f:=fun p : Pt => (p.1,x.1,p.2)) (by fun_prop)
  exact congrFun (commute (c2 ht)) (δ,x.2)

lemma lap_d (δ : ℝ) (x : Pt) :
    HasDerivAt (fun t => lap (Y t) x) (lap (phaseDeriv Y δ) x) δ := by
  have he := (hY.first.first.has δ x).add (hY.second.second.has δ x)
  rw [hY.first.commute_x,hY.second.commute_y,hY.commute_x,hY.commute_y] at he
  exact he

lemma residual_d (g : Geometry) (A : ℝ → Field) (hh : 0 < h) (δ : ℝ) (x : Pt) :
    HasDerivAt (fun t => g.residual A h (Y t) x)
      (g.P h (Geometry.recover A h (Y δ)) (phaseDeriv Y δ) x) δ := by
  have hu := hY.has δ x
  have he := (((hY.lap_d δ x).const_mul (-(h^2))).add
    (hu.const_mul (2*g.Bh A h x))).sub (hu.pow 2)
  convert he using 1
  · rfl
  simp only [Geometry.P,Geometry.potential,Geometry.recover,Geometry.Bh,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

end Joint

end Tangential.WaveResidual
