module
public import Proofs.DeformTest.HalfPulse

/-! An explicit negative direction and the full translation nullity for the deformed pulse. -/
@[expose] public noncomputable section
namespace Tangential.DeformTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia
open Ends Nodal DeformMove

variable {c : Cells} {W Z f U : Field} {η : ℝ} {t : Option ℝ} {u v : Jet}

lemma along_direction (hz : Frame f Z) : reflect Z f = f :=
  diagonal hz (fun z => let ⟨a,ha,_⟩ := hz.aligned z; ⟨a,ha⟩)

lemma mean_self (a η : ℝ) : mean η a a = a := by unfold mean; ring

lemma free_mass (hm : StrongMode t U 0 f) (hz : Frame f Z) :
    0 < cellMass t (jet f) := by
  by_contra! hn
  have he : f = 0 := hm.form.eq_zero_of_mass hm.smooth.continuous
    (le_antisymm hn (CellForm.mass_nonneg ..))
  rw [he] at hz
  exact hz.nonzero

lemma add_free (hu : Matched U) (hm : StrongMode t U 0 f) (hv : CellForm t v) :
    cellQ t U (v + jet f) = cellQ t U v := by
  rw [← energy_self,energy_add hu hv hm.form (hv.add hm.form),hm.energy_left (hv.add hm.form),
    zero_mul,add_zero,energy_comm,energy_add hu hv hm.form hv,hm.energy_left hv,zero_mul,
    add_zero,energy_self]

lemma pulse_kernel (hc : c.Planar) (hz : UnitFrame c.Q Z) (hη : η ∈ Icc (0:ℝ) 1) :
    kernel (planeD Z) planeMass (realQ (c.U c.Q) η) (jet (dy c.Q),jet (dy c.Q)) := by
  have hm := pulse_mode hc
  have hu := (hc.1.matched_iff _).mpr (Or.inr ((hc.2.2.2.1.2.1 _).mpr rfl).1.1)
  refine (real_laws hz (c.U c.Q) hη).to_kernel ?_ ?_
  case refine_2 => exact free_mass hm hz.toFrame
  refine ⟨⟨hm.form,hm.form,EventuallyEq.of_eq (along_direction hz.toFrame).symm⟩,fun v hv => ?_⟩
  exact congrArg₂ (mean η) (add_free hu hm hv.1) (add_free hu hm hv.2.1)

lemma negative_pair (hu : Matched U) (hu' : CellForm t u) (hv : CellForm t v)
    (h0 : cellQ t U u = 0) (he : energy t U u v ≠ 0) :
    ∃ a : ℝ, cellQ t U (a • u + v) < 0 := by
  let a := (-1-cellQ t U v)/(2*energy t U u v)
  have ha : a * (2*energy t U u v) = -1-cellQ t U v :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero he)
  refine ⟨a,?_⟩
  have h : cellQ t U (a • u + v) = a^2 * cellQ t U u +
      2*a * energy t U u v + cellQ t U v := HalfGap.q_linear hu'.2.1 hv.2.1 hu _
  rw [h,h0]
  linarith only [ha]

lemma pulse_negative (hc : c.Planar) (hz : UnitFrame c.Q Z) (hη : η ∈ Icc (0:ℝ) 1) :
    Directions ℝ (Below (planeD Z) planeMass (realQ (c.U c.Q) η) 0) 1 := by
  have hu := (hc.1.matched_iff _).mpr (Or.inr ((hc.2.2.2.1.2.1 _).mpr rfl).1.1)
  have hm := pulse_mode hc
  let u := part Ends.H (dy c.Q)
  let v := jet (test Z (patch 1))
  have h1 := half_form (crest_side hc) hm.form
  have ht := admissible hz patch_profile
  have h2 := jet_form (t:=none) (ht.smooth.of_le (by simp)) trivial ht.confined
  have hd : planeD Z (u,u) := by
    refine ⟨h1,h1,EventuallyEq.of_eq (diagonal hz.toFrame (f:=u.1) ?_).symm⟩
    intro z
    obtain ⟨a,ha,_⟩ := hz.aligned z
    by_cases hp : 0 < z
    · exact ⟨a,fun s =>
        (indicator_of_mem (show (s,z) ∈ Ends.H from hp) _).trans (ha s)⟩
    exact ⟨0,fun s => by rw [zero_mul]; exact
      indicator_of_notMem (show (s,z) ∉ Ends.H from hp) _⟩
  have hf : planeD Z (v,v) := ⟨h2,h2,EventuallyEq.of_eq (diagonal hz.toFrame (f:=v.1)
    (fun z => ⟨patch 1 z,fun s => mul_comm _ _⟩)).symm⟩
  obtain ⟨a,ha⟩ := negative_pair hu h1 h2 (half_zero hm h1) (pulse_cross hc hz)
  apply (real_laws hz _ hη).neg_dir (plane_add hz (plane_scalar hd a) hf)
  change mean η (cellQ none (c.U c.Q) (a • u + v)) (cellQ none (c.U c.Q) (a • u + v)) < 0
  rwa [mean_self]

theorem pulse_counts (hc : c.Planar) (hz : UnitFrame c.Q Z) (hη : η ∈ Icc (0:ℝ) 1)
    (a : ℝ) : PlaneCounts c (shift c.Q a) (rescaled c (shift Z a)) η := by
  have hl := real_laws hz (c.U c.Q) hη
  have hk := hl.null_dir (pulse_kernel hc hz hη)
  obtain ⟨d,hd,he⟩ := pulse_exclusion hc hz.toFrame hη
  have hh := hl.one_one hd he (pulse_negative hc hz hη) hk
  have ht := real_change hc.1 Z c.Q a η
  exact ⟨ht.negative.mpr hh.1,(ht.nullity hl.add).mpr hh.2⟩

end Tangential.DeformTest

