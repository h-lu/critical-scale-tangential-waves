module
public import Proofs.PhaseFull
public import Proofs.Quantization.Roots
public import Proofs.CylOrder.Gap
public import Proofs.WaveQuasi.Transfer
public import Proofs.WaveCircle.Complement

/-! Quantization, separation and the nonlinear complement for one common physical family. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology
open PhaseBuild WaveParam

theorem WaveCircle.separated {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ : ℝ}
    (d : Built g c A I₀) :
    (waves d).p.Realization g c A I₀ ∧
      ∀ P : ℝ, 0 < P → (waves d).Quantization g I₀ P ∧
        (waves d).p.CylinderGap g c A I₀ P ∧
        (waves d).TransferGap g A I₀ P ∧ (waves d).Complement g A I₀ P := by
  have hr := PhaseReference.realization d
  refine ⟨hr,fun P hP => ?_⟩
  exact ⟨Waves.quantization (b:=waves d) hr.2.2.2.2 d.geo d.range.1 hP,
    CylOrder.cylinder d hP,WaveQuasi.transfer d (waves d).w hP,WaveCircle.complement d hP⟩

theorem Support.separated_levels : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, g.Upper c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, b.p.Realization g c A I₀ ∧
        ∀ P : ℝ, 0 < P → b.Quantization g I₀ P ∧ b.p.CylinderGap g c A I₀ P ∧
          b.TransferGap g A I₀ P ∧ b.Complement g A I₀ P := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper hg h.lines ha hC hs
  refine ⟨A,hu,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu hi
  exact ⟨waves d,WaveCircle.separated d⟩

end Tangential
