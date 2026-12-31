module
public import Proofs.Levels.Multiplicity

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h : ℝ} {u : Field} {b : System g h u}

theorem System.Resolution.spectrum (r : b.Resolution) : g.Spectrum h u := by
  have ht : Tendsto (g.eigenvalue h u) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [r.level]
    exact r.top
  refine ⟨?_,ht,?_,fun a => ?_,fun a => ?_⟩
  · rintro (_|i) hi (_|j) hj hij
    · simp at hi
    · simp at hi
    · simp at hj
    rw [r.level,r.level]
    exact r.mono (Nat.le_of_succ_le_succ hij)
  · rintro (_|i) hi
    · omega
    refine ⟨rfl,?_⟩
    rw [r.level]
    obtain ⟨f,hf,_⟩ := r.mode i
    exact ⟨f,hf⟩
  · let D := {i | r.l i < a}
    have hd : D.Finite := (r.finite_le a).subset fun i (hi : r.l i < a) => hi.le
    let := hd.fintype
    refine ⟨D.ncard,r.exactly (· < a) hd,?_⟩
    rw [← fintypeCard_eq_ncard]
    exact r.count_below (j:=fun i : D => i.val) Subtype.val_injective (fun i => i.property)
      (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
  let N := {i | r.l i = a}
  have hn : N.Finite := (r.finite_le a).subset fun i (hi : r.l i = a) => hi.le
  let := hn.fintype
  refine ⟨N.ncard,r.exactly (· = a) hn,?_⟩
  rw [← fintypeCard_eq_ncard]
  exact r.count_mode (j:=fun i : N => i.val) Subtype.val_injective (fun i => i.property)
    (fun i hi => ⟨⟨i,hi⟩,rfl⟩)

theorem _root_.Tangential.Geometry.spectrum_of_smooth (hg : g.Admissible) (hh : 0 < h)
    (hs : ContDiffOn ℝ ∞ (g.potential h u) g.closed) : g.Spectrum h u := by
  obtain ⟨b⟩ := system_of_smooth hg hh hs
  obtain ⟨r⟩ := b.resolution
  exact r.spectrum

theorem _root_.Tangential.Geometry.Solution.spectrum (hu : g.Solution h u) (hg : g.Admissible) :
    g.Spectrum h u := Geometry.spectrum_of_smooth hg hu.1 (hu.potential_smooth hg)

end Tangential.Wall
