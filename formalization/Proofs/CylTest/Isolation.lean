module
public import Proofs.CylTest.Remainder

/-! Uniform exclusion of a second variational label in the gap-scale window. -/
@[expose] public noncomputable section
namespace Tangential.CylTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylStrip CylPath CylColumns CylSize CylReturn CylNear Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e ε : ℝ} {v k : Pt} {φ ψ : Line}
    {q : ℕ → Section d B R} {α : ℝ}


lemma constant_zero {z : ℕ → ℝ} (hz : Tendsto (fun j => a*z j) atTop (𝓝 0))
    (hb : ∀ j, 1/2 ≤ |z j|) : a = 0 := by
  have hh : |a| * (1/2) ≤ |(0:ℝ)| := by
    refine ge_of_tendsto hz.abs (Eventually.of_forall fun j => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  rw [abs_zero] at hh
  exact abs_nonpos_iff.mp (by linarith)

lemma both_zero (H : Limit q s ρ y I α)
    (hf : Follows (fun j => (q j).sol) (a • leadE d ρ y I α er + b • leadE d ρ y I α et)) :
    a = 0 ∧ b = 0 := by
  have ht := vanishing H hf (v:=et) (.inr rfl)
  have hr := vanishing H hf (v:=er) (.inl rfl)
  simp only [phase_zero,mul_zero,add_zero] at ht
  have ha := constant_zero ht fun j => (le_neg.mpr (radial_negative (q j))).trans (neg_le_abs _)
  simp only [ha,zero_mul,zero_add] at hr
  exact ⟨ha,constant_zero hr fun j => (phase_positive (q j)).trans (le_abs_self _)⟩

theorem isolated (d : Built g c A I₀) (hP : 0 < P) : Isolated d P := by
  by_contra hn
  obtain ⟨B,R,q,s,ρ,y,I,α,H⟩ := sequence d hP hn
  obtain ⟨σ,a,b,hσ,hf,hnz⟩ := H.nonzero
  obtain ⟨ha,hb⟩ := both_zero (H.subseq hσ) hf
  exact hnz.elim (fun h => h ha) (fun h => h hb)

end Tangential.CylTest
