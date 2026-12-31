module
public import Proofs.RecoverSize.Both

/-! The original small-distance alternative and the converse for the same constructed wave family. -/
@[expose] public noncomputable section
namespace Tangential.RecoverSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry PhaseDisk CylPath CapOrbit CapTrack CapDrift CapFinish WaveParam WaveSpatial WaveSignal RecoverOrbit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {B C D K L M J e ε η I₁ I₂ α β μ q m : ℝ} {f u v : Field}
  {z : ℝ → Pt} {Y : Coordinates} {X : Pt} {i j : ℕ} {b₀ : Waves}

theorem reference_converse (d : Built g c A I₀) (hl : g.Localization c A) :
    ∀ r : ℝ, 0 < r → ∃ ε : ℝ, 0 < ε ∧
    ∀ μ : ℝ, 0 < μ → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ Small fun h =>
      ∀ u, g.Solution h u →
        let e := d.approx.DistanceToRef g A h u
        e ∈ Icc (h^μ) ε → ∃ n I δ,
          (waves d).Recovered g A I₀ (2*μ+2) h u n I δ ∧ I < r ∧
          a*e^2 ≤ d.approx.d g h n ∧ d.approx.d g h n ≤ C*e^2 := by
  intro r hr
  obtain ⟨I₂,hI,hI'⟩ := exists_between (lt_min d.range.1 hr)
  obtain ⟨w⟩ := CapFinish.select d hl one_pos (le_refl 0) hI (lt_min_iff.mp hI').1.le
  refine ⟨w.η,w.eta,fun μ hμ => ?_⟩
  obtain ⟨hv,ht⟩ := lt_min_iff.mp hI'
  obtain ⟨K,L,hK,hL,he⟩ := both w hl hv ht hμ
  obtain ⟨a,C,ha,hC,hq⟩ := (WaveDistinct.curve d (2*μ+2) (by positivity)).1
  refine ⟨a/K,C*L,by positivity,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [he,Wall.small_iff.mp hq] with h hf hg u hu e hd
  have hz : near w h u := Or.inr ⟨hu,hd.2⟩
  obtain ⟨n,I,δ,hw,hI,h₁,h₂⟩ := hf u hz hd.1
  obtain ⟨h₃,h₄⟩ := ((hg.2.2 n).2 I hw.1.1).2
  refine ⟨n,I,δ,hw,hI,le_trans ?_ h₃,h₄.trans ?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hK]
    linarith only [mul_le_mul_of_nonneg_left h₁ ha.le]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hC.le

theorem converse (d : Built g c A I₀) (hl : g.Localization c A) : (waves d).Converse g A I₀ :=
  ⟨RecoverFit.section_converse d hl,reference_converse d hl⟩

theorem recovered (d : Built g c A I₀) (hl : g.Localization c A) :
    RecoveredFamily g c A I₀ (waves d) :=
  ⟨WaveBand.constructed d,PhaseSection.identity d,CapFinish.capture d hl,converse d hl⟩

end Tangential.RecoverSize
