module
public import Proofs.PhaseSection.State

/-! Uniform control of the rotation average of the section form. -/
@[expose] public noncomputable section
namespace Tangential.PhaseSection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseBuild PhaseInterior PhaseBracket PhaseLine PhaseBound
open PhaseDecay hiding wave
open PhaseFlux PhaseUpper PhaseAverage

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y ρ : ℝ} {x : WPoint} {q p : Point} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v w : Data} {F G : ℝ → Data} {f : Profile}

variable (d : Built g c A I)

lemma average (n : ℕ) :
    Bounded (bandD I) n (fun t => rotationAverage (form d t) + 1) := by
  obtain ⟨J,hJ⟩ := PhaseAction.extension d
  let K : ℝ → Speed := fun t q => J t q - q.2.2
  have hk (t) (ht : d.Valid t) : PhaseAction.Smooth (interior g c) (K t) :=
    fun p hp => ((hJ _ ht).1 p hp).sub (by fun_prop)
  have he (t) (ht : d.Valid t) (p) (hp : p ∈ interior g c) :
      K t (toSpeed p) = cart d t p - PhaseScalar.level p :=
    congrArg (· - PhaseScalar.level p) ((hJ _ ht).2 _ hp)
  have hb : Bounded (bandD I) n (fun t => K t ∘ toSpeed) := by
    refine (cartesian d n).congr ?_
    filter_upwards [d.valid] with t ht p hp
    filter_upwards [(opened d.geo c).mem_nhds (zone_patch d hp)] with y hy
    exact (he _ ht _ hy).symm
  have hd := PhaseAction.lift_dir d (d.valid.mono hk) hb PhaseAction.j
  have hz : Bounded (bandD I) n 0 := Jets.zero
  refine (hz.sub hd).congr ?_
  filter_upwards [d.valid] with t ht p hp
  filter_upwards [(opened d.geo c).mem_nhds (zone_patch d hp)] with y hy
  have hh := PhaseBracket.descent (stable_patch g c) (u:=pos d t) (v:=mom d t)
    (profile d ht) (momentum d ht) (hk t ht)
    (fun q hq => (he _ ht q hq).trans (by rw [flux_eq d ht hq])) hy
  change 0 - _ = rotationAverage (form d t) y + 1
  rw [zero_sub]
  exact hh.symm

end Tangential.PhaseSection
