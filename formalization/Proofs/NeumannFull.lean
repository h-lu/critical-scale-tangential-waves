module
public import Proofs.WaveBand.Slope
public import Proofs.AutoFull

/-! Neumann waves in the full power window, with one upper solution and one physical family. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped ContDiff Topology
open PhaseBuild WaveParam

namespace WaveBand

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ : ℝ}

theorem traces (d : Built g c A I₀) : (waves d).BandTraces g A I₀ := by
  obtain ⟨r,hr,hu⟩ := below d
  refine ⟨r,hr,fun m hm P hp => ?_⟩
  obtain ⟨b,hb,hv⟩ := signal d hp hm.1
  refine ⟨b,hb,?_⟩
  filter_upwards [hu P hp,WaveSignal.raw d hp hm.1,hv] with h hs he ht n I hi ha δ hd
  exact ⟨hs n I hi ha.2 δ,(he n I hi ha.1 δ hd).1,ht n I hi ha.1 δ hd⟩

theorem constructed (d : Built g c A I₀) : Constructed g c A I₀ (waves d) := by
  have hr := (WaveCircle.separated d).1
  exact ⟨hr,WaveDistinct.curve d,Waves.fixed_band d.act d.geo d.range hr
    (fun _ hp => WaveDistinct.exact_waves d hp) (traces d)⟩

end WaveBand

theorem neumann_waves : ∃ c : Cells, c.CellTheory ∧
    ∀ g : Geometry, g.Admissible → ∃ A : ℝ → Field, UpperTheory g c A ∧
      ∀ I₀ ∈ Ioo 0 (g.Imax c), ∃ b : Waves, Constructed g c A I₀ b := by
  obtain ⟨c,F,T,h⟩ := action_data
  refine ⟨c,h.theory,fun g hg => ?_⟩
  obtain ⟨A,a,C,ha,hC,hs⟩ := Wall.select_family hg
  have hu := Wall.upper_theory hg h.lines h.planar.2.1 h.planar.2.2.1 ha hC hs
  refine ⟨A,hu,fun _ hi => ?_⟩
  obtain ⟨d⟩ := PhaseBuild.build h hg hu.1 hi
  exact ⟨waves d,WaveBand.constructed d⟩

end Tangential
