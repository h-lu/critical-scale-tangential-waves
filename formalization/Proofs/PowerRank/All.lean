module
public import Proofs.PowerRank.Wave

/-! The comparison holds for all matched profiles, including the degeneracy at the stationary lower line. -/
@[expose] public noncomputable section
namespace Tangential.PowerRank
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation MovingTest GrowingFlux PowerForm PowerTrial
open Module PowerSpace

variable {c : Cells} {V W U R : Field} {ρ k d a b : ℝ} {f g : PowerForm.D}
  {ι : Type} {J I : Set ℝ} {S : Submodule ℝ PowerForm.D} {p q : Line}

variable {X : Field} {t δ x y z T : ℝ} {E : Submodule ℝ PowerForm.D}

theorem all_cells (e : Model c W R ρ k d) : Ready mass e.A k d (scalar R) := by
  rcases (e.planar.1.matched_iff W).mp e.matched with hw|hw
  · exact e.lines (Or.inl hw)
  rcases matched_unit e.planar e.matched with he|he|⟨_,Z,hZ⟩
  · exact e.lines (Or.inl he)
  · exact e.lines (Or.inr he)
  obtain ⟨X,F,x,hX,_,hx,_⟩ := GrowthGap.representative e.planar e.matched hZ.varies e.axis
  rcases hX with rfl|⟨T,hT⟩
  · exact pulse e hw hZ.varies hx
  exact wave e hw hZ.varies hx hT

open PowerSelect TubeMeasure

variable {g₀ : Geometry}

theorem model (e : Focus g₀ c) : Model c e.W e.R e.ρ (e.C+1) e.d := by
  refine ⟨e.data.planar,e.matched,e.axis,e.pos,add_pos e.data.bound one_pos,e.data.gap,?_⟩
  intro p
  have ht := ((e.tests.potential p _ tendsto_const_nhds).const_mul (e.ρ^2)).add_const (e.C+1)
  refine ge_of_tendsto ht ?_
  filter_upwards [ModeScale.slot_mem e.center e.ρ (tendsto_const_nhds (x:=p))] with n hn
  let u := chart g₀ (e.H n) (ModeScale.slot e.ρ (e.H n) (e.L n) p)
  have hu : u ∈ g₀.Ω := zone_subset e.data.geo (maps e.data.geo hn)
  have hh := wall (e.data.walls n) u hu
  have hm := div_nonneg (mul_nonneg e.data.pos.le (e.data.geo.frame.distance_nonneg u))
    (e.center.pos n).le
  change 1 ≤ e.ρ^2 * ((e.ρ^2)⁻¹ * (g₀.potential (e.H n) (e.U n) u - 0)) + (e.C+1)
  rw [mul_inv_cancel_left₀ (sq_pos_of_pos e.pos).ne',sub_zero]
  exact (le_add_of_nonneg_right hm).trans hh

theorem exclude (e : Focus g₀ c) {C : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (h : ∀ᶠ l in atTop, ∀ N, ∃ X Y, PowerSpace.Chain mass (model e).A (e.C+1) e.d
      (scalar e.R) N X Y (loss C N l) (PowerSpace.budget C N l) ∧ δ ≤ length mass (X 0)) : False := by
  obtain ⟨_,_,_,hp⟩ := all_cells (model e)
  exact PowerSpace.exclude hp hC hδ h

end Tangential.PowerRank
