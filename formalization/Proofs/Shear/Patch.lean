module
public import Proofs.Shear.Wall

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Flat
variable {S O P : Set Pt} {z : Pt} {c : Shear}

structure Patch (S : Set Pt) (c : Shear) (O : Set Pt) : Prop where
  opened : IsOpen O
  inside : ∀ p ∈ O, c.φ p ∈ S ↔ p ∈ Flat.D

structure Domain (S : Set Pt) : Prop where
  opened : IsOpen S
  compact : IsCompact (closure S)
  wall : ∀ z ∈ frontier S, ∃ f, Defines S z f

lemma domain {g : Geometry} (hg : g.Admissible) : Domain g.Ω :=
  ⟨hg.isOpen,hg.compact,hg.boundary⟩

lemma Domain.patch (h : Domain S) (hz : z ∈ closure S) :
    ∃ c : Shear, ∃ O, Patch S c O ∧ c.φ.symm z ∈ O := by
  suffices ∃ c : Shear, ∃ p, c.φ p = z ∧ ∀ᶠ v in 𝓝 p, c.φ v ∈ S ↔ v ∈ Flat.D by
    obtain ⟨c,p,hp,he⟩ := this
    obtain ⟨O,ho,hs,hm⟩ := mem_nhds_iff.mp he
    exact ⟨c,O,⟨hs,fun _ hh => ho hh⟩,by rw [← hp,c.φ.symm_apply_apply]; exact hm⟩
  by_cases hi : z ∈ S
  · let c : Shear := ⟨Axes.standard,z-Flat.up,fun _ => 0,contDiff_const,HasCompactSupport.zero⟩
    have he : c.φ Flat.up = z := by
      change ((Flat.up.1,Flat.up.2+0):Pt)+(z-Flat.up) = _
      rw [add_zero,Prod.mk.eta,add_sub_cancel]
    refine ⟨c,Flat.up,he,?_⟩
    filter_upwards [(h.opened.preimage c.φ.continuous).mem_nhds
      (show Flat.up ∈ c.φ ⁻¹' S by rw [mem_preimage,he];exact hi),
      Flat.opened.mem_nhds (show Flat.up ∈ Flat.D from (zero_lt_one : (0:ℝ) < 1))]
      with p hp hD using iff_of_true hp hD
  have hb : z ∈ frontier S := ⟨hz,fun hz' => hi (interior_subset hz')⟩
  obtain ⟨f,hf⟩ := h.wall _ hb
  obtain ⟨c,he,hh⟩ := flatten_boundary hf
  exact ⟨c,0,he,hh⟩

namespace Patch
variable (h : Patch S c O)
include h

lemma smaller (hP : IsOpen P) (hs : P ⊆ O) : Patch S c P :=
  ⟨hP,fun p hp => h.inside p (hs hp)⟩

lemma side_eq : c.dom S ∩ O = side O := by
  ext p
  exact ⟨fun hp => ⟨(h.inside p hp.2).mp hp.1,hp.2⟩,fun hp => ⟨(h.inside p hp.2).mpr hp.1,hp.2⟩⟩

lemma edge (p : Pt) (hp : p ∈ O) : c.φ p ∈ closure S ↔ p ∈ closure Flat.D := by
  change p ∈ c.φ ⁻¹' closure S ↔ _
  rw [Homeomorph.preimage_closure]
  constructor
  · intro hm
    apply _root_.mem_closure_iff.mpr
    intro V hV h₁
    obtain ⟨q,⟨hq,ho⟩,hs⟩ := _root_.mem_closure_iff.mp hm (V ∩ O)
      (hV.inter h.opened) ⟨h₁,hp⟩
    exact ⟨q,hq,(h.inside q ho).mp hs⟩
  intro hm
  exact closure_mono (show side O ⊆ c.dom S from fun q hq => (h.inside q hq.2).mpr hq.1)
    (rim_closure h.opened ⟨hm,hp⟩)

lemma rim_map : MapsTo c.φ (rim O) (closure S) :=
  fun p hp => (h.edge p hp.2).mpr hp.1
lemma back_map : MapsTo c.φ.symm (closure S ∩ (c.φ.symm ⁻¹' O)) (rim O) := by
  intro p hp
  exact ⟨(h.edge _ hp.2).mp (by simpa using hp.1),hp.2⟩

lemma zero_coord (hs : IsOpen S) {p : Pt} (hp : p ∈ O)
    (ht : c.φ p ∈ frontier S) : p.2 = 0 := by
  have h₀ := (h.edge p hp).mp ht.1
  rw [closure_D] at h₀
  exact le_antisymm (not_lt.mp fun h₁ => ht.2 (hs.interior_eq.symm ▸
    (h.inside _ hp).mpr h₁)) h₀

lemma wall_point {p : Pt} (hp : p ∈ O) (ht : p.2 = 0) : c.φ p ∈ frontier S := by
  refine ⟨(h.edge p hp).mpr ?_,fun hi => ?_⟩
  · rw [closure_D];exact ht.ge
  exact (ne_of_gt ((h.inside _ hp).mp (interior_subset hi))) ht

end Patch

end Tangential.Wall
