module
public import Proofs.WaveQuasi.Relative

/-! The physical transfer clause with the actual normalized phase field of the R2 trial. -/
@[expose] public noncomputable section
namespace Tangential.WaveQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial CylColumns CylSize WaveResidual

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

open scoped RealInnerProductSpace

open Wall LevelInverse

variable {U : Wall.System g h u} {X Y : graph g.Ω} {R₁ R₂ : H g.Ω} {J₁ J₂ : Jet}


theorem transfer (d : Built g c A I₀) (b : CircleFamily) (hP : 0 < P) :
    (family d b).TransferGap g A I₀ P := by
  obtain ⟨a,ha,hw⟩ := WaveCut.windows d hP
  obtain ⟨K,_,hg⟩ := guards d
  refine ⟨a,ha,fun m hm => ?_⟩
  obtain ⟨C,hC,hc⟩ := hw m hm
  have ht : 0 < P+2+1 := by positivity
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,Wall.small_iff.mp hc,hg,relative d hP ht,
    CylReturn.smaller d.range.1 (show (0:ℝ) < 4 by norm_num) ha P]
    with h hh hv hg' hr hs n I hz δ
  have z := circuit hh hz
  have hi := (Real.rpow_pos_of_pos z.pos P).trans_le hz.2.1.1
  obtain ⟨hp,he⟩ := hr _ _ z hz.2.1.1 δ
  have hw' := hv _ _ z hz.2.1.1 δ
  have hguard := hg' _ _ z δ
  have hu := hw'.unrestricted z hguard
  have hq := compression z hguard hw' (Real.rpow_pos_of_pos z.pos (P+2+1)).le
    (hs _ hz.2.1) hp he
  dsimp only
  rw [psi_eq z hi b]
  exact ⟨hp,hq,hu⟩

end Tangential.WaveQuasi
