module
public import Proofs.WaveLevel.Bounds

/-! The prescribed phase window, index and zero-level eigenspace for every critical phase. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm CylPath WaveTrial WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

open WaveOps

lemma window (z : Data d h I n) (hc : (waves d).Critical g A h n I δ)
    (hp : 0 < AlongPhase d h I δ) (hw : Window d a b h I δ n e)
    (hv : ‖J g.Ω (velocity d h I δ) - √(2*I) • direction d h I δ‖ ≤
      √(2*I)/4 * ‖direction d h I δ‖)
    (hβ : ∀ γ : ℝ, b*gapScale h I ≤ γ →
      |deriv (coefficient d h I) δ| ≤ γ*(√(2*I)/4)) :
    (waves d).PhaseWindow g A a h n I δ := by
  obtain ⟨⟨U⟩,_⟩ := systems z δ
  obtain ⟨W⟩ := U.resolution
  have hs := W.spectrum
  obtain ⟨ht,ε,_,hb⟩ := hw
  have hz := critical_zero z hc hp
  have hI := z.posI
  have h₀ : Branch U (velocity d h I δ) (direction d h I δ)
      (width d a h I) (deriv (coefficient d h I) δ) √(2*I) :=
    ⟨hb.pos,by rw [z.direction_norm]; exact z.length_pos δ,by positivity,
      variation z U hz,hv,hβ _ ht⟩
  refine ⟨hb.pos,hs,hb.negative (a:= -width d a h I) hs (by linarith only [hb.pos]) le_rfl,
    abs_le.mp hb.near.le,hb.simple hs,fun i hi he => hb.unique hi ?_,
    (sign hb h₀).trans (energy_sign z hz hp).symm,fun hl =>
      ⟨negative_index hb hs hl,nonsingular hb hs hl.ne⟩, fun hl =>
      ⟨other_index hb hs hl.le,nonsingular hb hs hl.ne'⟩, fun hl =>
      ⟨other_index hb hs hl.ge,singular hb hs hl,fun v hh =>
        span hb h₀ hl (phase_cont z δ) ?_ hh⟩⟩
  · exact (abs_le.mpr he).trans (show width d a h I ≤ 2*width d a h I by
      linarith only [hb.pos])
  rw [velocity,WaveEnergy.value_velocity z]
  exact z.tangent_ae δ

theorem phase_window (d : Built g c A I₀) (hP : 0 < P) :
    ∃ a : ℝ, 0 < a ∧ Small fun h => ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → (waves d).PhaseWindow g A a h n I δ := by
  obtain ⟨a,b,ha,hb,hw⟩ := windows d hP
  obtain ⟨C,_,ht⟩ := hw 1 one_pos
  refine ⟨a,ha,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,WaveEquation.data d hP,WaveEquation.positive d hP,
    Wall.small_iff.mp ht,velocity_bound d hP,coefficient_bound d hP hb]
    with h hh hz hp hu hv he n I hr δ hc
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hh hr
  have hi := hr.2.1.1
  exact window (hz I n z hi) hc (hp I n z hi δ) (hu I n z hi δ)
    (hv I n z hi δ) (he I n z hi δ)

theorem level_flat (d : Built g c A I₀) (hP : 0 < P) :
    Flat fun e h => ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, |(waves d).phaseLevel g A h n I δ| ≤ e := by
  obtain ⟨a,b,_,_,hw⟩ := windows d hP
  intro m hm
  obtain ⟨C,hC,ht⟩ := hw m hm
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,Wall.small_iff.mp ht] with h hh hu n I hr δ
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hh hr
  obtain ⟨_,_,he,hb⟩ := hu I n z hr.2.1.1 δ
  exact hb.center.trans he

end Tangential.WaveLevel
