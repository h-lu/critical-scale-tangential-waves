module
public import Proofs.DeformTest.Green

/-! A cut translation derivative and a compact test along the direction at the pulse crest. -/
@[expose] public noncomputable section
namespace Tangential.DeformTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia
open Ends Nodal

variable {c : Cells} {Z W f U : Field} {S : Set Pt}

lemma half_form (h : Side S f) (hf : CellForm none (jet f)) :
    CellForm none (part S f) := by
  have hm := h.opened.measurableSet.nullMeasurableSet (μ := volume.restrict (region none))
  refine ⟨h.weak,confined_iff.mpr ⟨⟨hf.l2.indicator hm,hf.2.1.1.2.1.indicator hm,
    hf.2.1.1.2.2.indicator hm⟩,?_⟩,trivial⟩
  have he : normalWeight * (part S f).1 = S.indicator (normalWeight*f) := by
    ext x
    by_cases hx : x ∈ S <;> simp [part,hx]
  rw [he]
  exact (confined_iff.mp hf.2.1).2.indicator hm

lemma half_zero (h : StrongMode none U 0 f)
    (hv : CellForm none (part S f)) : cellQ none U (part S f) = 0 := by
  have he := h.weak hv
  rw [zero_mul] at he
  rw [← energy_self]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [part,cross,jet,hx]

lemma crest_side (hc : c.Planar) : Side Ends.H (dy c.Q) := by
  have hq := hc.2.2.2.1
  have hw := ((hq.2.1 _).mpr rfl).1.1
  refine ⟨(dy_smooth (hw.smooth hc.1.isUpper)).of_le (by simp),H_open,?_,
    fun p hp => (hq.2.2.2.1 p.1 p.2 hp).ne⟩
  intro p hp
  have hh : closure Ends.H ⊆ {p : Pt | 0 ≤ p.2} :=
    closure_minimal (fun x hp => (show 0 < x.2 from hp).le) (isClosed_le continuous_const continuous_snd)
  have h0 : p.2 = 0 := le_antisymm (le_of_not_gt fun ht =>
    hp.2 (H_open.interior_eq.symm ▸ (show p ∈ Ends.H from ht))) (hh hp.1)
  rw [← Prod.eta p,h0]
  exact hq.2.2.1.dy_zero (hw.1.1.differentiable (by decide)) _

lemma pulse_mode (hc : c.Planar) : StrongMode none (c.U c.Q) 0 (dy c.Q) := by
  have hq := ((hc.2.2.2.1.2.1 _).mpr rfl).1
  exact hq.1.dy_mode hc.1.isUpper trivial (hq.decays hc.1.isUpper)

lemma compact_profile {q : Line} (h : compactLine q) : Profile none q := by
  have hs (f : Line) (hf : compactLine f) : MemLp f 2 (volume.restrict (spanZ none)) := by
    rw [spanZ,Measure.restrict_univ]
    exact hf.1.continuous.memLp_of_hasCompactSupport hf.2
  have hb {f : Line} (hf : compactLine f) : ∃ C, ∀ z, |f z| ≤ C := by
    obtain ⟨C,hC⟩ := hf.bounded
    exact ⟨C,fun z => hC (0,z) trivial⟩
  exact ⟨h.1,hs q h,hs _ h.der,hb h,hb h.der⟩

lemma patch_profile : Profile none (patch 1) :=
  compact_profile ⟨patch_reg _,patch_compact one_pos⟩

lemma test_vanish {p : Pt} (hp : 2 ≤ p.2) :
    test Z (patch 1) =ᶠ[𝓝 p] 0 := by
  have he := patch_zero one_pos (x:=p.2) (fun hh => by linarith [hh.2])
  filter_upwards [continuous_snd.continuousAt (x:=p) |>.tendsto |>.eventually he] with u hu
  simp only [test,Pi.mul_apply,transverse,hu,Pi.zero_apply,mul_zero]

lemma pulse_cross (hc : c.Planar) (hz : UnitFrame c.Q Z) :
    energy none (c.U c.Q) (part Ends.H (dy c.Q)) (jet (test Z (patch 1))) ≠ 0 := by
  have hq := hc.2.2.2.1
  have hw := ((hq.2.1 _).mpr rfl).1.1
  have hs := slope_ne hz.toFrame (hq.2.2.1.dy_zero (hw.1.1.differentiable (by decide)))
  have he := boundary hc.1 hw two_pos hz patch_profile
  have h1 : patch 1 0 = 1 := by
    rw [patch,zero_add,ramp_right one_pos (by norm_num),ramp_left one_pos (by norm_num),sub_zero]
  have h2 : patch 1 2 = 0 := (patch_zero one_pos (by norm_num : (2:ℝ) ∉ Ioc (-1) 1)).eq_of_nhds
  rw [h1,h2,mul_zero,zero_sub,mul_one] at he
  suffices hh : energy none (c.U c.Q) (part Ends.H (dy c.Q)) (jet (test Z (patch 1))) =
      -slope c.Q Z 0 from hh ▸ neg_ne_zero.mpr hs
  rw [energy,region,Measure.restrict_univ,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=slab 2) (fun p hp => ?_)]
  · refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards [slab_mem 2] with p hp
    simp [cross,part,jet,show p ∈ Ends.H from hp.1]
  by_cases ht : p ∈ Ends.H
  · have h := test_vanish (Z:=Z) (p:=p) (le_of_not_gt fun hh => hp ⟨ht,hh⟩)
    have hd := (admissible hz patch_profile).smooth.differentiable (by simp) p
    have hx : dx (test Z (patch 1)) p = 0 := by
      rw [dx_eq hd,h.fderiv_eq]
      simp
    have hy : dy (test Z (patch 1)) p = 0 := by
      rw [dy_eq hd,h.fderiv_eq]
      simp
    simp [cross,jet,hx,hy,h.eq_of_nhds]
  simp [cross,part,ht]

end Tangential.DeformTest

