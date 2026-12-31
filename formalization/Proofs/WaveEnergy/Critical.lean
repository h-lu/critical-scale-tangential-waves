module
public import Proofs.WaveEnergy.Variation

/-! Identification of critical points with genuine solutions and the exact circle criterion. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

variable (z : Data d h I n)
include z

lemma periodic : Function.Periodic ((waves d).energy g A h n I) tau := by
  intro δ
  have hw : (waves d).w h n I (δ+tau) = (waves d).w h n I δ :=
    corrected_period z.toCircuit z.posI δ
  rw [Waves.energy,Waves.energy,hw]

lemma identity (δ : ℝ) :
    deriv ((waves d).energy g A h n I) δ =
      (waves d).multiplierB g A h n I δ * AlongPhase d h I δ := by
  rw [derivative z,z.multiplier,z.factor,WaveEquation.scalar,← mul_assoc,
    mul_inv_cancel_right₀ (z.length_pos δ).ne']

lemma critical (δ : ℝ)
    (ha : ∀ w, g.DeficitSolution A h w ↔ g.Solution h (Geometry.recover A h w))
    (hp : 0 < AlongPhase d h I δ) :
    (waves d).Critical g A h n I δ ↔ g.Solution h ((waves d).u A h n I δ) := by
  rw [Waves.Critical,identity z,mul_eq_zero,or_iff_left hp.ne',z.zero_iff,ha]
  rfl

lemma circle (ha : ∀ w, g.DeficitSolution A h w ↔ g.Solution h (Geometry.recover A h w))
    (hp : ∀ δ, 0 < AlongPhase d h I δ)
    (hc : ContDiffOn ℝ ∞ (Function.uncurry (corrected d h I)) (univ ×ˢ g.closed)) :
    (waves d).Circle g A h n I := by
  refine ⟨smooth z,periodic z,?_,?_⟩
  · intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · refine ⟨hc,fun δ => ⟨?_,z.neumann δ⟩⟩
      exact fun _ _ => congrFun (corrected_period z.toCircuit z.posI δ) _
    · obtain rfl := Set.mem_singleton_iff.mp hf
      exact ⟨(WaveTrial.smooth z.toCircuit).contDiffOn,fun δ =>
        ⟨fun _ _ => congrFun (WaveTrial.periodic d h I δ) _,PhaseReference.neumann d.geo.isOpen
          (WaveTrial.test z.toCircuit δ)⟩⟩
  intro δ
  refine ⟨cut z.toCircuit (waves d).w δ,?_,?_,z.orthogonal δ,?_,?_,critical z δ ha (hp δ)⟩
  · rw [z.phase]; exact z.length_pos δ
  · rw [z.unit_eq,z.multiplier]; exact z.scaled δ
  · rw [z.unit_eq]; exact hp δ
  · rw [z.unit_eq]; exact identity z δ

omit z in
lemma eventually_critical (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ,
      ((waves d).Critical g A h n I δ ↔ g.Solution h ((waves d).u A h n I δ)) := by
  obtain ⟨_,_,_,_,hh⟩ := d.upper.1
  filter_upwards [WaveEquation.data d hP,WaveEquation.positive d hP,Wall.small_iff.mp hh]
    with h hz hp ha I n y hi δ
  exact critical (hz I n y hi) δ ha.2.2.2.2.2.2 (hp I n y hi δ)

end Tangential.WaveEnergy
