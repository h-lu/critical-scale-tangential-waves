module
public import Proofs.PhaseSolve.Smooth

/-! The equation, flux and gauge on the axis by continuity and rotation invariance. -/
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

lemma fixed_origin (hy : Cov b U Y) (hp : p ∈ U) (hz : PhaseScalar.level p = 0) :
    ∀ α, turn b α (Y p) = Y p := by
  intro α
  rw [← hy.spin p hp,show sweep p α = p by
    rw [← at_axis hz]; exact PhaseOrbit.origin _ _ _]

lemma axis_phase (hy : Cov b U Y) (hp : p ∈ U) (hz : PhaseScalar.level p = 0) :
    ⟪PhaseRadial.sine b p.2.2,b.R (Y p)⟫ = 0 := by
  have ht := fixed_origin b hy hp hz
  have he := PhaseDisk.right b π (Y p)
  rw [ht,cos_pi,sin_pi,zero_mul,add_zero,neg_one_mul] at he
  rw [PhaseRadial.sine,← ht (angle p.2.2),turn_inner]
  change b.phaseCoeff (-1) (Y p) = 0
  linarith only [he]

variable (hu : DiskDomain c U) (hy : Adjusted b U Y m)
include h hu hy

theorem fixed (hp : p ∈ U) : Fixed b p.2.2 (Y p) (m p) (solution b p.2.2 (Y p)) := by
  let G := fun q : Point => solution b q.2.2 (Y q)
  have hg : Cov b U G := cov_solution b h hu hy
  rcases (level_nonneg p).eq_or_lt with hz|hz
  · have hs : ContinuousAt (fun q : Point => L b q.2.2 (G q)) p :=
      ((project (p:=p) (L_smooth b h (hu.small p hp))).clm_apply (hg.smooth _ hp)).continuousAt
    refine ⟨through (hu.opened.mem_nhds hp) hs (hy.cov.smooth _ hp).continuousAt
      (fun q hq hq' => (solved b h ⟨hq',hu.small _ hq⟩ (hy.ready q hq hq')).equation),
      ?_,axis_phase b hg hp hz.symm⟩
    rw [hy.target.zero _ hp hz.symm,Q,level_zero.mp hz.symm,forcing_zero,inner_zero_left,zero_div]
  exact solved b h ⟨hz,hu.small p hp⟩ (hy.ready p hp hz)

end Tangential.PhaseSolve
