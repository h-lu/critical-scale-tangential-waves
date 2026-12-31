module
public import Proofs.RecoverFit.Absorb

/-! Uniform recovery and uniqueness at a fixed admissible power, then the full section statement. -/
@[expose] public noncomputable section
namespace Tangential.RecoverFit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CylPath WaveTrial WaveParam Wall WaveOps WaveEquation RecoverOrbit 

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {B C D K L M R e ε η I₁ I₂ α β μ q m : ℝ} {f u v F G : Field}
  {U V W X Y Z₁ : H g.Ω} {w : Coord g.Ω} {i j : ℕ} {b₀ : Waves}

lemma recover_eq (hh : 0 < h) (he : g.equal (deficit A h u) v) :
    g.equal u (Geometry.recover A h v) := by
  intro x hx
  conv_lhs => rw [← Wall.recover_deficit hh A u]
  simp only [Geometry.recover,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he hx]

theorem identify (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ u, g.DeficitSolution A h (deficit A h u) →
        (∃ α, g.Size (deficit A h u-trial d h I α) (h*h^(exponent P))) →
        ∃ δ, (waves d).Recovered g A I₀ P h u n I δ := by
  filter_upwards [d.valid,absorb d hP,WaveDistinct.parameters d hP] with h hv ha hp n I hn u hu he
  have z : Circuit d h 1 I n := WaveTrial.circuit hv hn
  obtain ⟨δ,hδ,hc⟩ := ha I n z hn.2.1.1 _ hu he
  have hw : g.equal u ((waves d).u A h n I δ) := recover_eq hv.1 hδ
  refine ⟨δ,⟨hn,hc,hw⟩,fun i J β hβ => ?_⟩
  exact (hp i J hβ.1 β hβ.2.1 n I δ hn hc).mp (hβ.2.2.symm.trans hw)

theorem on_section (w : CapFinish.Selection d I₁ I₂ B) (hl : g.Localization c A) (hb : I₂ < I₀)
    (hP : 0 < P) :
    AllOrders fun e h => ∀ u, near w h u → h^P ≤ initial w h u →
      ∃ n I δ, (waves d).Recovered g A I₀ (P+1) h u n I δ ∧ |I - initial w h u| ≤ e := by
  intro m hm
  have hp : 0 < P+1 := by positivity
  let q := m + 1 + exponent (P+1)
  have ht := exponent_pos hp
  have hq : 0 < q := by unfold q; positivity
  filter_upwards [RecoverPhysical.trial_close w hl hb hP q hq,w.uniform,identify d hp,
    Wall.Jet.small_one,CapField.upper_sol d] with h hc hw hi hh ha u hu hz
  obtain ⟨n,I,hn,hI,hf⟩ := hc u hu hz
  have he : h^q ≤ h*h^(exponent (P+1)) := by
    rw [mul_comm,← Real.rpow_add_one hh.1.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by unfold q; linarith)
  obtain ⟨δ,hδ⟩ := hi n I hn u ((hw u hu).1.pde d.geo ha)
    ⟨arg w h u,fun x hx => (hf x hx).trans he⟩
  exact ⟨n,I,δ,hδ,hI.trans (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by unfold q; linarith))⟩

theorem section_converse (d : Built g c A I₀) (hl : g.Localization c A) :
    ∀ I₁ ∈ Ioo 0 I₀, ∀ B : ℝ, 0 < B →
    ∃ ε η r : ℝ, 0 < ε ∧ 0 < η ∧ 0 < r ∧
    ∃ Y : Coordinates, d.approx.Captured g A I₀ I₁ B ε η r Y ∧
      ∀ p : ℝ, 0 < p → Flat fun e h => ∀ u, d.approx.CloseSection g A I₁ B ε η h u →
        h^p ≤ action (Y h u 0) → ∃ n I δ,
          (waves d).Recovered g A I₀ (p+1) h u n I δ ∧ |I - action (Y h u 0)| ≤ e := by
  intro I₁ hI B hB
  obtain ⟨J,hJ,hJ'⟩ := exists_between hI.2
  obtain ⟨w⟩ := CapFinish.select d hl hB hI.1.le hJ hJ'.le
  exact ⟨w.ε,w.η,w.r,w.eps,w.eta,w.rad,w.Y,w.captured,fun _ hp => (on_section w hl hJ' hp).flat⟩

end Tangential.RecoverFit
