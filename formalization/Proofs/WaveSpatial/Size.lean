module
public import Proofs.WaveTubeJets.Interpolate

/-! The common size bound and the full tangential layer estimate for all critical waves. -/
@[expose] public noncomputable section
namespace Tangential.WaveSpatial
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath WaveTrial WaveParam WaveEquation WaveSheet WaveTubeJets Wall.Layer

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f : Field} {i j k : ℕ} {C B K e R : ℝ}

structure Ready (d : Built g c A I₀) (P C h I δ : ℝ) (n : ℕ) : Prop where
  path : Circuit d h 1 I n
  low : h^P ≤ I
  upper : g.Solution h (A h)
  first : g.Size (A h - g.m) (C*h)
  sol : g.Solution h (WaveLevel.actual d h I δ)
  size : g.Size (WaveLevel.actual d h I δ - g.m) (C*h)
  defsol : g.DeficitSolution A h (corrected d h I δ)

lemma ready (d : Built g c A I₀) (hP : 0 < P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n I, (waves d).Root g I₀ P h n I → ∀ δ,
      (waves d).Critical g A h n I δ → Ready d P C h I δ n := by
  obtain ⟨_,L,_,hL,hu⟩ := d.upper.1
  obtain ⟨K,hK,hk⟩ := WaveParam.trial_bound d 0
  obtain ⟨B,hB,hb⟩ := correction_jets d hP 0 1 one_pos
  refine ⟨L+(K+B),by positivity,?_⟩
  filter_upwards [Wall.small_iff.mp hu,hk,Wall.small_iff.mp hb,d.valid,
    WaveEnergy.eventually_critical d hP] with h ha ht he hv hc n I hr δ hδ
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  have hi := hr.2.1.1
  have hh := z.pos
  have hl := hv.2.1
  have hs := (hc I n z hi δ).mp hδ
  have hu := ha.2.2.2.1
  refine ⟨z,hi,ha.1,fun x hx => (hu x hx).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hh.le),hs,?_,
    (ha.2.2.2.2.2.2 _).mpr hs⟩
  intro x hx
  have h₁ := ht I n z δ x
  have h₂ := he I n z hi δ x
  rw [WaveResidual.jet_zero] at h₁
  rw [WaveResidual.jet_zero,Real.rpow_one] at h₂
  have hm : |corrected d h I δ x| ≤ K+B :=
    (abs_add_le ..).trans (add_le_add h₁ (h₂.trans (mul_le_of_le_one_right hB.le hl)))
  rw [Pi.sub_apply,WaveLevel.actual,Geometry.recover,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,sub_right_comm,abs_sub_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hh]
  have h₃ : |A h x - g.m x| ≤ L*h := hu x hx
  linarith only [mul_le_mul_of_nonneg_left hm hh.le,h₃]

theorem layer (d : Built g c A I₀) (hP : 0 < P) (M : ℕ) (hM : 2 ≤ M) :
    Estimate fun C h => ∀ n I, (waves d).Root g I₀ P h n I →
      ∀ δ, (waves d).Critical g A h n I δ → g.Layer h ((waves d).u A h n I δ) C M 1 := by
  obtain ⟨C,hC,hc⟩ := ready d hP
  obtain ⟨B,hB,hb⟩ := Wall.Layer.of_size d.geo hC M hM
  refine ⟨B,hB,Wall.small_iff.mpr ?_⟩
  filter_upwards [hc,Wall.small_iff.mp hb] with h hz ht n I hr δ hδ
  exact ht _ (hz n I hr δ hδ).sol (hz n I hr δ hδ).size

lemma local_tube (hg : g.Admissible) (hR : 0 < R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x : Pt, |x.2| ≤ R → |h*x.2| < g.r₀ := by
  filter_upwards [Wall.Jet.small_one,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hg.tubular.1 hR))] with h hh ht x hx
  rw [abs_mul,abs_of_pos hh.1]
  exact (mul_le_mul_of_nonneg_left hx hh.1.le).trans_lt ((lt_div_iff₀ hR).mp ht)

end Tangential.WaveSpatial
