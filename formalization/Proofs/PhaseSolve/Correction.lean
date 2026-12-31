module
public import Proofs.PhaseSolve.Pivot

/-! Cancellation of the entire first-mode error by the radial and phase tests. -/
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

variable (hz : action Z ∈ Ioo 0 c.jMax) (hi : IsUnit (both b Z)) (hn : factor b Z ≠ 0)
include h hz hi hn

lemma radial_nonzero : ⟪cosine b Z,b.R (E b Z)⟫ ≠ 0 := by
  intro he
  have hh := gain_projection b h hz.2 hi
  rw [resonance_eq b Z,he,E_gauge b h hz.2,zero_smul,zero_smul,zero_add] at hh
  have hg : gain b Z = 0 :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1 (hh.trans (map_zero _).symm)
  apply (mul_ne_zero hz.1.ne' hn)
  rw [← gain_flux b h hz.2,hg,Q,map_zero,inner_zero_right,zero_div]

lemma tests (hx : ⟪b.resonance (b.R x),b.R (E b Z)⟫ = 0)
    (hy : ⟪b.resonance (b.R x),b.R (null b Z)⟫ = 0) :
    b.resonance (b.R x) = 0 ∧ ⟪PhaseRadial.sine b Z,b.R x⟫ = 0 := by
  rw [resonance_eq b Z,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    E_gauge b h hz.2,mul_zero,add_zero] at hx
  have hc := (mul_eq_zero.mp hx).resolve_right (radial_nonzero b h hz hi hn)
  rw [resonance_eq b Z,hc,zero_smul,zero_add,real_inner_smul_left] at hy
  have hs := (mul_eq_zero.mp hy).resolve_right (null_pair b h hz)
  exact ⟨by rw [resonance_eq b Z,hc,hs,zero_smul,zero_smul,zero_add],hs⟩

lemma remove_modes (hf : Ready b Z f H₀)
    (he : L b Z y = f + b.resonance (b.R (r • E b Z-y))) (hq : Q b Z y = H₀) :
    Fixed b Z f H₀ y := by
  have ha := radial_pair b h hz.2 y
  rw [he,inner_add_left,add_div,hq] at ha
  have he' : ⟪b.resonance (b.R (r • E b Z-y)),b.R (E b Z)⟫ = 0 := by
    apply (div_eq_zero_iff.mp (show ⟪b.resonance (b.R (r • E b Z-y)),b.R (E b Z)⟫ /
      c.LStar = 0 by linarith only [ha,hf.balance])).resolve_right b.pos.ne'
  have hb := L_green b Z y (null b Z)
  rw [null_eq b h hz,inner_zero_right,he,inner_add_left,hf.phase,zero_add] at hb
  obtain ⟨hp,hs⟩ := tests b h hz hi hn he' hb
  rw [hp,add_zero] at he
  rw [map_sub,inner_sub_right,map_smul,real_inner_smul_right,E_gauge b h hz.2,
    mul_zero,zero_sub,neg_eq_zero] at hs
  exact ⟨he,hq,hs⟩

lemma correction (hf : Ready b Z f H₀)
    (hr : action Z * r * factor b Z = H₀ - Q b Z (baseSolve b Z f)) :
    Fixed b Z f H₀ (baseSolve b Z f + r • gain b Z) := by
  refine remove_modes b h hz hi hn (r:=r) hf ?_ ?_
  · have he : both b Z (baseSolve b Z f + r • gain b Z) =
        f + r • b.resonance (b.R (E b Z)) := by
      rw [map_add,map_smul,gain_projection b h hz.2 hi,baseSolve,invert hi]
    rw [both_apply] at he
    rw [map_sub,map_sub,map_smul,map_smul,← add_sub_assoc]
    exact eq_sub_of_add_eq he
  rw [Q_add,Q_smul,gain_flux b h hz.2]
  linarith only [hr]

end Tangential.PhaseSolve
