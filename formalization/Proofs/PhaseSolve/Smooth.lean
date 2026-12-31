module
public import Proofs.PhaseSolve.Families

/-! Smoothness through the zero action disk, by division of the remaining scalar equation. -/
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

variable (hu : DiskDomain c U) (hy : Adjusted b U Y m)
include h hu hy

lemma remainder :
    Target (regular b U) (fun p => m p-Q b p.2.2 (baseSolve b p.2.2 (Y p))) := by
  have hm := hy.target.mono (regular_sub b U)
  have hf := (cov_forcing b h hu).mono (regular_sub b U)
  refine ⟨hm.toBasic.sub (hf.pair (cov_base b h hu hy.cov)),fun p hp hz => ?_⟩
  rw [hm.zero _ hp hz,Q,level_zero.mp hz,forcing_zero,inner_zero_left,zero_div,sub_zero]

lemma scalar_solve :
    ∃ r : Point → ℝ, Basic (regular b U) r ∧ ∀ p ∈ regular b U,
      action p.2.2*r p*factor b p.2.2 = m p-Q b p.2.2 (baseSolve b p.2.2 (Y p)) := by
  have hr := remainder b h hu hy
  obtain ⟨s,hs,he⟩ := divide_action (regular_domain b h hu).opened hr.toBasic hr.zero
  have hf : Basic (regular b U) (fun p => factor b p.2.2) :=
    ⟨fun p hp => project (factor_smooth b h (hu.small p hp.1) hp.2.1),
      fun p hp => factor_spin b h (hu.small p hp.1) hp.2.1⟩
  refine ⟨_,hs.div hf (fun _ hp => hp.2.2),fun p hp => ?_⟩
  rw [mul_assoc,div_mul_cancel₀ _ hp.2.2]
  exact he p hp

lemma smooth_near (hp : p ∈ regular b U) :
    ContDiffAt ℝ ∞ (fun q : Point => solution b q.2.2 (Y q)) p := by
  obtain ⟨r,hr,he⟩ := scalar_solve b h hu hy
  have hs := (cov_base b h hu hy.cov).smooth _ hp
  have ht := (hr.smooth _ hp).smul
    (project (gain_smooth b h (hu.small p hp.1) hp.2.1))
  refine (hs.add ht).congr_of_eventuallyEq ?_
  filter_upwards [(regular_domain b h hu).opened.mem_nhds hp] with q hq
  change solution b q.2.2 (Y q) = baseSolve b q.2.2 (Y q) + r q • gain b q.2.2
  rcases (act q.2.2).eq_or_lt with hz|hz
  · simp only [PhaseDisk.origin.mp hz.symm,solution_origin,
      gain_zero,smul_zero,add_zero]
  exact agreement b h ⟨hz,hu.small q hq.1⟩ hq.2.1 hq.2.2 (hy.ready q hq.1 hz) (he q hq)

theorem smooth (hp : p ∈ U) :
    ContDiffAt ℝ ∞ (fun q : Point => solution b q.2.2 (Y q)) p := by
  rcases (level_nonneg p).eq_or_lt with hz|hz
  · exact smooth_near b h hu hy (at_zero b h hp hz.symm)
  have hs := (project (p:=p) (pin_smooth b h ⟨hz,hu.small p hp⟩)).clm_apply (hy.cov.smooth p hp)
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(level_smooth p).continuousAt.eventually (lt_mem_nhds hz)] with q hq
  exact solution_pos b hq _

theorem cov_solution : Cov b U (fun p => solution b p.2.2 (Y p)) := by
  refine ⟨fun _ hp => smooth b h hu hy hp,fun p hp α => ?_⟩
  rw [hy.cov.spin _ hp]
  exact solution_spin b h (hu.small p hp) α _

end Tangential.PhaseSolve
