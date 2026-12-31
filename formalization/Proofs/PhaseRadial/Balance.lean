module
public import Proofs.PhaseRadial.Null

/-! Elimination of the frequency unknown by a symmetric pairing with the Euler derivative. -/
@[expose] public noncomputable section
namespace Tangential.PhaseRadial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath PhaseOrbit PhaseScalar
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α r d H₀ : ℝ}
  {x y z f : H c.LStar}
variable (b : Frame c c.LStar) (h : ActionData c F P)

structure Ready (Z : Pt) (f : H c.LStar) (H₀ : ℝ) : Prop where
  phase : ⟪f,b.R (null b Z)⟫ = 0
  balance : ⟪f,b.R (E b Z)⟫ / c.LStar + delta c Z * H₀ = 0

structure Fixed (Z : Pt) (f : H c.LStar) (H₀ : ℝ) (y : H c.LStar) : Prop where
  equation : L b Z y = f
  flux : Q b Z y = H₀
  gauge : ⟪sine b Z,b.R y⟫ = 0

def numerator (Z : Pt) (f : H c.LStar) (H₀ : ℝ) :=
  ⟪f,b.R (E b Z)⟫ / c.LStar + delta c Z * H₀

lemma Q_add (Z : Pt) (x y : H c.LStar) : Q b Z (x+y) = Q b Z x + Q b Z y := by
  rw [Q,Q,Q,map_add,inner_add_right,add_div]

lemma Q_smul (Z : Pt) (r : ℝ) (x : H c.LStar) : Q b Z (r • x) = r * Q b Z x := by
  rw [Q,Q,map_smul,real_inner_smul_right,mul_div_assoc]

include h in
lemma L_zero : L b 0 = b.J b.linePoint := by
  apply ContinuousLinearMap.ext
  intro x
  rw [L,disk_zero,jac,ratio,act_zero,h.localLaw.value]
  simp [b.lines.kStar_pos.ne']

include h

lemma radial_pair (hz : action Z < c.jMax) (y : H c.LStar) :
    ⟪L b Z y,b.R (E b Z)⟫ / c.LStar = -(delta c Z * Q b Z y) := by
  rw [L_green,eq_neg_of_add_eq_zero_left (radial_equation b h hz),
    inner_neg_right,real_inner_smul_right,real_inner_comm,Q]
  ring

lemma normalized (hz : action Z ∈ Ioo 0 c.jMax)
    (hf : ⟪f,b.R (null b Z)⟫ = 0) (hd : 2*action Z*d = numerator b Z f H₀) :
    Ready b Z (f-d • forcing b Z) (H₀-d*inertia c Z) := by
  constructor
  · rw [inner_sub_left,hf,real_inner_smul_left,compatible b h hz,mul_zero,sub_zero]
  rw [inner_sub_left,real_inner_smul_left,sub_div,mul_div_assoc,← Q]
  rw [numerator] at hd
  linear_combination -hd - d * radial_flux b h hz.2

lemma recover_flux (hz : action Z ∈ Ioo 0 c.jMax) (hf : Ready b Z f H₀)
    (hy : L b Z y = f) : Q b Z y = H₀ := by
  have he := hf.balance
  rw [← hy,radial_pair b h hz.2] at he
  exact mul_left_cancel₀ (delta_ne h hz.2 hz.1) (by linarith)

lemma fixed_unique (hz : action Z ∈ Ioo 0 c.jMax) (hx : Fixed b Z f H₀ x) (hy : Fixed b Z f H₀ y) :
    x = y := by
  obtain ⟨a,ha⟩ := (kernel b h hz (x-y)).mp (by rw [map_sub,hx.equation,hy.equation,sub_self])
  have he : ⟪sine b Z,b.R (x-y)⟫ = 0 := by rw [map_sub,inner_sub_right,hx.gauge,hy.gauge,sub_zero]
  rw [ha,map_smul,real_inner_smul_right] at he
  rw [(mul_eq_zero.mp he).resolve_right (null_pair b h hz),zero_smul] at ha
  exact sub_eq_zero.mp ha

end Tangential.PhaseRadial
