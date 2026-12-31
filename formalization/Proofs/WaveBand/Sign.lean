module
public import Proofs.WaveBand.Upper

/-! The corrected value lies strictly below p on a fixed interval of small actions. -/
@[expose] public noncomputable section
namespace Tangential.WaveBand
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma radial (d : Built g c A I₀) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n →
      ∀ δ y, |trial d h I δ (g.γ y) - d.approx.ref h (g.γ y)| ≤ B*√(2*I) := by
  obtain ⟨B,hB,hb⟩ := WaveSheet.centered d (PhaseReference.truncate d 0).left 0 0
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with h ht I n z δ y
  have he := ht I z.toPath δ (y/h,0)
  have hx : |h*0| < g.r₀ := by simpa using d.geo.tubular.1
  rw [WaveTubeJets.mixed_zero,WaveTubeJets.mixed_zero,pow_zero,mul_one] at he
  change |base d h I δ (y/h,0) - base d h 0 0 (y/h,0)| ≤ _ at he
  rwa [base_eq z δ (x:=(y/h,0)) hx,reference_eq z.valid (x:=(y/h,0)) hx,
    position,mul_div_cancel₀ _ z.pos.ne',mul_zero,Arc.tube_zero] at he

lemma reserve (hB : 0 < B) (hμ : 0 < μ) :
    ∃ r > 0, ∀ I ≤ r, B*√(2*I) ≤ μ/2 := by
  refine ⟨(μ/2/B)^2/2,by positivity,fun I hi => ?_⟩
  rw [← le_div_iff₀' hB]
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  linarith

theorem below (d : Built g c A I₀) :
    ∃ r > 0, ∀ P : ℝ, 0 < P → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I,
      (waves d).Root g I₀ P h n I → I ≤ r → ∀ δ y,
        (waves d).u A h n I δ (g.γ y) < g.p (g.γ y) := by
  obtain ⟨μ,hμ,hm⟩ := separation d
  obtain ⟨B,hB,hb⟩ := radial d
  obtain ⟨r,hr,hu⟩ := reserve hB hμ
  obtain ⟨K,hK,hk⟩ := (PhaseReference.reference d).2.2
  obtain ⟨C,hC,hc⟩ := error d 0
  refine ⟨r,hr,fun P hP => ?_⟩
  obtain ⟨L,hL,hl⟩ := correction_jets d hP 0 1 one_pos
  filter_upwards [hb,hc,Wall.small_iff.mp hk,Wall.small_iff.mp hl,d.valid,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (half_pos hμ)
      (add_pos (add_pos hK hC) hL)))] with h ht he hw hv hz hh n I hi hI δ y
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hz hi
  have h₁ := (ht I n z δ y).trans (hu I hI)
  have h₂ := hw y 0 (by simpa using d.geo.tubular.1)
  rw [Arc.tube_zero,Geometry.S,mul_zero,zero_div] at h₂
  have h₃ := he y
  rw [iteratedDeriv_zero,Pi.sub_apply] at h₃
  have h₄ := hv I n z hi.2.1.1 δ (g.γ y)
  rw [WaveResidual.jet_zero,Real.rpow_one] at h₄
  have h₅ := (lt_div_iff₀' (add_pos (add_pos hK hC) hL)).mp hh
  have hs : background g A h y < corrected d h I δ (g.γ y) := by
    rw [corrected,Pi.add_apply]
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).2,
      (abs_le.mp h₄).1,h₅,hm y]
  change (A h (g.γ y) - g.p (g.γ y))/h < _ at hs
  change A h (g.γ y) - h * corrected d h I δ (g.γ y) < _
  linarith only [(div_lt_iff₀ z.pos).mp hs]

end Tangential.WaveBand
