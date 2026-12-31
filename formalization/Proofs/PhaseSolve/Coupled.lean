module
public import Proofs.PhaseSolve.Axis

/-! Smooth solution of the normalized phase and flux equations at every action. -/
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

structure Sources (U : Set Point) (Y : Point → H c.LStar) (m : Point → ℝ) : Prop where
  cov : Cov b U Y
  target : Target U m
  orthogonal : ∀ p ∈ U, 0 < action p.2.2 → ⟪Y p,b.R (null b p.2.2)⟫ = 0

structure Coupled (U : Set Point) (Y : Point → H c.LStar) (m : Point → ℝ)
    (W : Point → H c.LStar) (n : Point → ℝ) : Prop where
  cov : Cov b U W
  basic : Basic U n
  rate : ∀ p ∈ U, 2*action p.2.2 * n p = numerator b p.2.2 (Y p) (m p)
  formula : ∀ p ∈ U, W p = solution b p.2.2 (Y p - n p • forcing b p.2.2)
  equation : ∀ p ∈ U, L b p.2.2 (W p) + n p • forcing b p.2.2 = Y p
  flux : ∀ p ∈ U, Q b p.2.2 (W p) + n p * inertia c p.2.2 = m p
  gauge : ∀ p ∈ U, ⟪PhaseRadial.sine b p.2.2,b.R (W p)⟫ = 0

variable (hu : DiskDomain c U) (hy : Sources b U Y m)
include h hu hy

lemma frequency :
    ∃ n, Basic U n ∧ ∀ p ∈ U, 2*action p.2.2*n p = numerator b p.2.2 (Y p) (m p) := by
  have hn : Basic U (fun p => numerator b p.2.2 (Y p) (m p)) :=
    (hy.cov.pair (cov_E b h hu)).add ((basic_delta h hu).mul hy.target.toBasic)
  have hz (p) (_ : p ∈ U) (hz : PhaseScalar.level p = 0) :
      numerator b p.2.2 (Y p) (m p) = 0 := by
    rw [numerator,level_zero.mp hz,E_zero,map_zero,inner_zero_right,zero_div,delta_zero,
      zero_mul,zero_add]
  obtain ⟨d,hd,he⟩ := divide_action hu.opened hn hz
  refine ⟨_,hd.div (constant U 2) (by intros; norm_num),fun p hp => ?_⟩
  rw [← he p hp,PhaseScalar.level]
  ring

lemma adjust (hn : Basic U n)
    (he : ∀ p ∈ U, 2*action p.2.2*n p = numerator b p.2.2 (Y p) (m p)) :
    Adjusted b U (fun p => Y p - n p • forcing b p.2.2)
      (fun p => m p - n p * inertia c p.2.2) := by
  have hi := basic_inertia h hu
  refine ⟨hy.cov.sub ((cov_forcing b h hu).scale hn),
    ⟨hy.target.toBasic.sub (hn.mul hi.toBasic),fun p hp hz => ?_⟩,
    fun p hp hz => normalized b h ⟨hz,hu.small p hp⟩ (hy.orthogonal p hp hz) (he p hp)⟩
  rw [hy.target.zero _ hp hz,hi.zero _ hp hz,mul_zero,sub_zero]

theorem solve : ∃ W n, Coupled b U Y m W n := by
  obtain ⟨n,hn,he⟩ := frequency b h hu hy
  have ha := adjust b h hu hy hn he
  have hf := fun p hp => fixed b h hu ha (p:=p) hp
  exact ⟨_,n,cov_solution b h hu ha,hn,he,fun _ _ => rfl,
    fun p hp => eq_sub_iff_add_eq.mp (hf p hp).equation,
    fun p hp => eq_sub_iff_add_eq.mp (hf p hp).flux,fun p hp => (hf p hp).gauge⟩

end Tangential.PhaseSolve
