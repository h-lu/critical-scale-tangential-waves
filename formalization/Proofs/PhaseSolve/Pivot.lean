module
public import Proofs.PhaseSolve.Covariance

/-! Invertibility conditions on an invariant open set containing the entire zero section. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSolve
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar PhaseRadial
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
  {p : Point} {U : Set Point} {Y W : Point → H c.LStar} {m n : Point → ℝ}
variable (b : Frame c c.LStar) (h : ActionData c F P)

def regular (U : Set Point) := {p ∈ U | IsUnit (both b p.2.2) ∧ factor b p.2.2 ≠ 0}

lemma regular_sub (U : Set Point) : regular b U ⊆ U := fun _ hp => hp.1

include h

lemma at_zero (hp : p ∈ U) (hz : PhaseScalar.level p = 0) : p ∈ regular b U := by
  refine ⟨hp,?_⟩
  rw [level_zero.mp hz,both_zero b h,factor_zero]
  exact ⟨b.augmented_unit,by norm_num⟩

lemma response_smooth (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) :
    ContDiffAt ℝ ∞ (response b) Z :=
  (base_smooth b h hz hi).clm_apply (forcing_smooth b h hz)

lemma gain_smooth (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) :
    ContDiffAt ℝ ∞ (gain b) Z :=
  (E_smooth b h hz).add ((delta_smooth h hz).smul (response_smooth b h hz hi))

lemma factor_smooth (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) :
    ContDiffAt ℝ ∞ (factor b) Z := by
  have hy := (b.R.contDiff.contDiffAt.comp Z (response_smooth b h hz hi))
  have he := ((forcing_smooth b h hz).inner ℝ hy).div_const c.LStar
  have hd := (h.k_analytic _ ⟨act _,hz⟩).deriv.contDiffAt (n:=∞)
  exact contDiffAt_const.sub ((contDiffAt_const.mul
    (hd.comp Z (act_analytic _).contDiffAt)).mul ((inertia_smooth h hz).sub he))

lemma regular_domain (hu : DiskDomain c U) : DiskDomain c (regular b U) := by
  refine hu.cut (regular_sub b _) (isOpen_iff_mem_nhds.mpr ?_) ?_
  · intro p hp
    have hc : ContinuousAt (fun p : Point => p.2.2) p := by fun_prop
    have hi := ((both_smooth b h (hu.small p hp.1)).continuousAt.comp (f:=fun p : Point => p.2.2) hc).eventually
      (Units.isOpen.mem_nhds hp.2.1)
    have hf := ((factor_smooth b h (hu.small p hp.1) hp.2.1).continuousAt.comp (f:=fun p : Point => p.2.2) hc).eventually_ne
      hp.2.2
    exact (show ∀ᶠ q in 𝓝 p, q ∈ U from hu.opened.mem_nhds hp.1).and (hi.and hf)
  intro p hp α
  exact ⟨hu.stable p hp.1 α,unit_spin b h (hu.small p hp.1) hp.2.1 α,
    (factor_spin b h (hu.small p hp.1) hp.2.1 α).trans_ne hp.2.2⟩

lemma gain_flux (hz : action Z < c.jMax) :
    Q b Z (gain b Z) = action Z * factor b Z := by
  rw [gain,Q_add,Q_smul,factor]
  have he := radial_flux b h hz
  rw [delta] at he ⊢
  linear_combination he

lemma gain_projection (hz : action Z < c.jMax) (hi : IsUnit (both b Z)) :
    both b Z (gain b Z) = b.resonance (b.R (E b Z)) := by
  rw [gain,map_add,map_smul,response,baseSolve,invert hi,both_apply,add_right_comm,
    radial_equation b h hz,zero_add]

end Tangential.PhaseSolve
