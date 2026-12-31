module
public import Proofs.WaveCircle.Regular

/-! The entire physical circle and rapid H2 and multiplier estimates for every fixed lower action power. -/
@[expose] public noncomputable section
namespace Tangential.WaveCircle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

lemma circle (d : Built g c A I₀) (hP : 0 < P) :
    Small fun h => ∀ n I, (waves d).Root g I₀ P h n I → (waves d).Circle g A h n I := by
  obtain ⟨_,_,_,_,hh⟩ := d.upper.1
  apply Wall.small_iff.mpr
  filter_upwards [d.valid,WaveEquation.data d hP,WaveEquation.positive d hP,Wall.small_iff.mp hh]
    with h hv hz hp ha n I hr
  have hc := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  have he := hz I n hc hr.2.1.1
  exact WaveEnergy.circle he ha.2.2.2.2.2.2 (hp I n hc hr.2.1.1) (joint he)

theorem complement (d : Built g c A I₀) (hP : 0 < P) :
    (waves d).Complement g A I₀ P := by
  refine ⟨circle d hP,fun i m hm => ?_⟩
  obtain ⟨K,hK,hk⟩ := WaveLocal.estimate (Wall.domain d.geo)
  obtain ⟨C,hC,hc⟩ := flat_answer d hP i m hm
  obtain ⟨B,hB,hb⟩ := WaveEnergy.multiplier d hP i m hm
  refine ⟨K*C+B,by positivity,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid,WaveEquation.data d hP,Wall.small_iff.mp hc,Wall.small_iff.mp hb]
    with h hv hz ha hd n I hr δ
  have z := WaveTrial.circuit (b:=(waves d).w) (P:=P) hv hr
  have hi := hr.2.1.1
  have ht := (h2 (hz I n z hi) hk hK i δ).trans (mul_le_mul_of_nonneg_left
    (ha I n z hi δ) hK.le)
  rw [add_mul,mul_assoc]
  exact add_le_add ht (hd I n z hi δ)

end Tangential.WaveCircle
