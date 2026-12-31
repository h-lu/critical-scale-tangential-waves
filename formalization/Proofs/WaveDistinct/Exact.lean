module
public import Proofs.WaveDistinct.Opposite
public import Proofs.SeparatedFull

/-! The exact critical waves, with a common phase window and exact identification of all parameters. -/
@[expose] public noncomputable section
namespace Tangential.WaveDistinct
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild WaveShape WaveSheet WaveSpatial WaveSignal WaveTrial WaveParam WaveEquation CylPath

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B L K e : ℝ} {f q : Line} {u v : Field} {i j m : ℕ}

lemma winding (hg : g.Admissible) (he : g.equal u v) (f : Field)
    (hu : Maxima (g.trace (u-f)) g.ell n) (hv : Maxima (g.trace (v-f)) g.ell m) : n = m := by
  have ht : g.trace (u-f) = g.trace (v-f) := by
    funext y
    rw [Geometry.trace,Geometry.trace,Pi.sub_apply,Pi.sub_apply,he (subset_closure (hg.mem y))]
  rw [ht] at hu
  exact hu.2.symm.trans hv.2

theorem parameters (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → ∀ m J α,
        (waves d).Root g I₀ P h m J → (waves d).Critical g A h m J α →
        (g.equal ((waves d).u A h n I δ) ((waves d).u A h m J α) ↔
          n = m ∧ I = J ∧ SameAngle tau δ α) := by
  obtain ⟨_,_,_,_,hq⟩ := ((WaveCircle.separated d).2 P hP).1
  filter_upwards [d.valid,Wall.small_iff.mp hq,WaveSignal.centered d hP,injective d hP]
    with h hv ht hx hi n I hr δ hδ m J α hs hα
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  constructor
  · intro he
    have hn := winding d.geo (recover_equal z.pos he) _ (hx n I hr δ hδ).1 (hx m J hs α hα).1
    subst m
    have h₁ := (ht.2.2 n).1.mp (((ht.2.2 n).2 I hr).1)
    have h₂ := h₁.unique hr hs
    subst J
    exact ⟨rfl,rfl,(hi I n z hr.2.1.1 δ α).mp he⟩
  rintro ⟨rfl,rfl,h⟩
  exact (hi _ _ z hr.2.1.1 δ α).mpr h

theorem exact_waves (d : Built g c A I₀) (hP : 0 < P) :
    (waves d).ExactWaves g A I₀ P := by
  obtain ⟨a,ha,hw⟩ := WaveLevel.phase_window d hP
  obtain ⟨C,_,hz⟩ := ready d hP
  refine ⟨⟨a,ha,Wall.small_iff.mpr ?_⟩,fun r hr => ?_⟩
  · filter_upwards [Wall.small_iff.mp hw,hz,WaveEquation.data d hP,injective d hP,
      WaveSignal.centered d hP,parameters d hP,d.valid] with h hh hu hd hi ht he hv n I hr
    have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
    refine ⟨opposite (hd _ _ z hr.2.1.1) (hi _ _ z hr.2.1.1) (fun δ hδ => (hu n I hr δ hδ).sol)
      (hh n I hr), fun δ hδ => ?_⟩
    obtain ⟨h₁,h₂⟩ := ht n I hr δ hδ
    exact ⟨(hu n I hr δ hδ).sol,(hu n I hr δ hδ).defsol,h₁,h₂,hh n I hr δ hδ,he n I hr δ hδ⟩
  obtain ⟨C,hC,hf⟩ := WaveLevel.level_flat d hP r hr
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hf] with h hh n I hI δ _ using hh n I hI δ

theorem curve (d : Built g c A I₀) : (waves d).Curve g c A I₀ := by
  intro P hP
  obtain ⟨hq,_,_,hc⟩ := (WaveCircle.separated d).2 P hP
  exact ⟨hq,hc,WaveSpatial.estimates d hP,exact_waves d hP⟩

end Tangential.WaveDistinct
