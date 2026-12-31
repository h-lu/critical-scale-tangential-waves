module
public import Proofs.ConverseFull
public import Proofs.SelectEntry.Uniform
public import Proofs.IndexSpectrum.Limits

/-! One choice of wave family on the entire open action interval. The stress,
component law, entry, both spectral counts and spacing use one subsequence. -/
public noncomputable section
namespace Tangential
open Set PhaseBuild

namespace ActionData
variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}

theorem family (h : ActionData c F P) (hg : g.Admissible) (ha : g.Upper c A) :
    ∃ b : ℝ → Waves, ∀ I₀ ∈ Ioo 0 (g.Imax c),
      ∃ d : Built g c A I₀, b I₀ = WaveParam.waves d := by
  classical
  let D := fun I₀ hi => Classical.choice (PhaseBuild.build (I₀:=I₀) h hg ha hi)
  have hp := hg.imax_pos h
  have hc : g.Imax c / 2 ∈ Ioo 0 (g.Imax c) := ⟨half_pos hp,half_lt_self hp⟩
  refine ⟨fun I₀ => if hi : I₀ ∈ Ioo 0 (g.Imax c) then WaveParam.waves (D I₀ hi)
    else WaveParam.waves (D _ hc),fun I₀ hi => ⟨D I₀ hi,?_⟩⟩
  exact dite_eq_left hi

theorem selection (h : ActionData c F P) (hg : g.Admissible) (hl : g.Localization c A)
    {b : ℝ → Waves} (hf : ∀ I₀ ∈ Ioo 0 (g.Imax c),
      ∃ d : Built g c A I₀, b I₀ = WaveParam.waves d) : g.Selection c A b := by
  have hp := hg.imax_pos h
  obtain ⟨d,_⟩ := hf (g.Imax c / 2) ⟨half_pos hp,half_lt_self hp⟩
  intro B hb L U hs
  obtain ⟨φ,hφ,S,w⟩ := SelectStress.extract d hl hb hs
  have ht := SelectAverage.Selected.limits w
  exact ⟨φ,hφ,SelectCell.level g S,ht,(SelectLaw.rule w).components,SelectEntry.criterion w hf,
    IndexSpectrum.limits d hb w.seq ht,SelectAverage.Selected.spacing w⟩

end ActionData

theorem stress_selection : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ (A : ℝ → Field) (b : ℝ → Waves),
      UpperTheory g c A ∧
      (∀ I₀ ∈ Ioo 0 (g.Imax c), RecoveredFamily g c A I₀ (b I₀)) ∧
      g.Selection c A b ∧ g.RefinedSpacing c A := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper_theory hg h.lines h.planar.2.1 h.planar.2.2.1 ha hC hs
  obtain ⟨b,hb⟩ := h.family hg hu.1
  refine ⟨A,b,hu,fun I₀ hi => ?_,h.selection hg hu.2.1 hb,Refined.spacing h.planar hg hu.1⟩
  obtain ⟨d,he⟩ := hb I₀ hi
  rw [he]
  exact RecoverSize.recovered d hu.2.1

end Tangential
