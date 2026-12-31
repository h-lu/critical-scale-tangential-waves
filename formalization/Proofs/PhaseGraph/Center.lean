module
public import Proofs.PhaseGraph.Pairing

/-! The centered positive-action chart has exactly one translation direction and an invertible phase constraint. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {F : ℝ → Field} {P : Line} 
  {Z : Pt} {j α θ s t T r : ℝ} {x y : H c.LStar} {W : Field}
open PhaseDisk

variable (b : Frame c c.LStar) (h : ActionData c F P)

include h

lemma center_core (hj : j ∈ Ico 0 c.jMax) : Core c.LStar (b.B (center b j)) := by
  rw [← b.B_angles,centered b h hj]
  exact (PhaseDisk.core h hj).stretch h.lines.critical_period

lemma actual (hj : j ∈ Ioo 0 c.jMax) :
    stretch (c.k j/c.kStar) (b.B (center b j)) = c.W (tau/c.k j) := by
  rw [← b.angles_physical,centered b h (Ioo_subset_Ico_self hj),ActionData.angular hj,
    stretch_back (h.k_pos hj)]

lemma simple (hj : j ∈ Ioo 0 c.jMax) (y : H c.LStar) :
    op b (c.k j/c.kStar) (center b j) y = 0 ↔ ∃ a : ℝ, y = a • axis b (center b j) := by
  have hw := h.planar.wave (h.physical hj).1
  exact span b (div_pos (h.k_pos hj) h.lines.kStar_pos) (h.lines.ratio_period (h.k_pos hj)) h
    (center_core b h (Ioo_subset_Ico_self hj)) (by rw [actual b h hj]; exact hw.1)
    (by rw [actual b h hj]; exact hw.least)

lemma signal (hj : j ∈ Ioo 0 c.jMax) :
    b.phaseCoeff (-1) (axis b (center b j)) ≠ 0 := by
  have hr := div_pos (h.k_pos hj) h.lines.kStar_pos
  rw [b.phaseCoeff_pair,axis_value b (center_core b h (Ioo_subset_Ico_self hj)),
    ← stretch_inv hr (b.B (center b j)),actual b h hj]
  exact pair_nonzero h.lines hr (h.lines.ratio_period (h.k_pos hj)) (h.planar.wave (h.physical hj).1)

lemma pinned (hj : j ∈ Ioo 0 c.jMax) :
    IsUnit (pin b (c.k j/c.kStar) (center b j) (b.modeVec (-1))) := by
  obtain ⟨d⟩ := frame h.lines (div_pos tau_pos (h.k_pos hj))
  exact pin_unit b (principal_unit b d (div_pos (h.k_pos hj) h.lines.kStar_pos)
    (h.lines.ratio_period (h.k_pos hj))) (simple b h hj) (signal b h hj)

lemma center_analytic (hj : j ∈ Ioo 0 c.jMax) :
    AnalyticAt ℝ (center b) j := by
  obtain ⟨d⟩ := frame h.lines tau_pos
  refine (((d.periodMap b h.lines.critical_period).analyticAt _).comp
    (h.profile_analytic d hj)).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hj] with t ht
  have hv := (h.profile ht).1
  rw [Function.comp_apply,PhaseDisk.center,d.source_of_core hv,b.source_of_core (hv.stretch
    h.lines.critical_period),d.periodMap_input b h.lines.kStar_pos]
  rfl

end Tangential.PhaseGraph
