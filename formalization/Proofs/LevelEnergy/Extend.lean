module
public import Proofs.LevelEnergy.Local

/-! Removing a normal cutoff by convergence of the four pairings in the weak equation. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

lemma extend (hu : localForm (jet f)) (he : ∀ φ : Field, ContDiff ℝ 1 φ → HasCompactSupport φ →
    MovingTest.pair g φ = - MovingTest.pair (dx f) (dx φ) - MovingTest.pair (dy f) (dy φ))
    (hφ : ContDiff ℝ 1 φ) (hz : CompactZ φ) (ht : Test φ)
    (hx : Test (dx φ)) (hy : Test (dy φ)) (hi : Integrable (g*φ)) :
    MovingTest.pair g φ = - MovingTest.pair (dx f) (dx φ) - MovingTest.pair (dy f) (dy φ) := by
  have hl := pair_lim hi cutoff_lim
  have h₁ := pair_lim (ht.int (fst hu)) cutoff_der_lim
  have h₂ := pair_lim (hx.int (fst hu)) cutoff_lim
  have h₃ := pair_lim (hy.int (snd hu)) cutoff_lim
  have hh := (h₁.add h₂).neg.sub h₃
  simp only [mul_one,mul_zero,zero_add] at hl hh
  apply tendsto_nhds_unique hl
  apply hh.congr
  intro n
  have hp := cutoff_compact n
  have hr : ContDiff ℝ 1 (liftLine (cutoff n)*φ) := ((contDiff_line hp.1).of_le (by simp)).mul hφ
  have hd := (contDiff_dx hφ (m:=0) (by simp)).continuous
  rw [he _ hr (compact_x hz hp),normal_dx hφ hp,normal_dy hφ hp,
    ← MovingTest.pair_add (fst hu) (normal_test hφ.continuous hz hp.der) (normal_test hd hz.x hp)]
  rfl

lemma test_x (hf : ContDiff ℝ 1 f) (hu : localForm (jet f)) (hp : compactLine p) :
    Test (dx (transverse p*f)) := by
  rw [Transverse.dx_cut (hf.differentiable one_ne_zero) hp]
  exact mul_test (fst hu) hp

lemma test_y (hf : ContDiff ℝ 1 f) (hu : localForm (jet f)) (hp : compactLine p) :
    Test (dy (transverse p*f)) := by
  rw [Transverse.dy_cut (hf.differentiable one_ne_zero) hp]
  exact (mul_test (val hu) hp.der).add (mul_test (snd hu) hp)

end Tangential.LevelEnergy
