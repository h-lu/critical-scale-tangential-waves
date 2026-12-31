module
public import Proofs.TrialBound.Residual

/-! Integer square-root sums for the saved seven-coefficient bounds on each panel. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

lemma p00_tight : Tight p00 (1/10) := by
  have h := tighten p00.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p01_tight : Tight p01 (1/10) := by
  have h := tighten p01.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p02_tight : Tight p02 (1/10) := by
  have h := tighten p02.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p03_tight : Tight p03 (1/10) := by
  have h := tighten p03.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p04_tight : Tight p04 (2/10) := by
  have h := tighten p04.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p05_tight : Tight p05 (2/10) := by
  have h := tighten p05.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p06_tight : Tight p06 (2/10) := by
  have h := tighten p06.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p07_tight : Tight p07 (2/10) := by
  have h := tighten p07.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p08_tight : Tight p08 (4/10) := by
  have h := tighten p08.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p09_tight : Tight p09 (4/10) := by
  have h := tighten p09.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p10_tight : Tight p10 (4/10) := by
  have h := tighten p10.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p11_tight : Tight p11 (4/10) := by
  have h := tighten p11.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p12_tight : Tight p12 (6/10) := by
  have h := tighten p12.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p13_tight : Tight p13 (6/10) := by
  have h := tighten p13.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p14_tight : Tight p14 (6/10) := by
  have h := tighten p14.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p15_tight : Tight p15 (6/10) := by
  have h := tighten p15.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p16_tight : Tight p16 (6/10) := by
  have h := tighten p16.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p17_tight : Tight p17 (6/10) := by
  have h := tighten p17.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p18_tight : Tight p18 (6/10) := by
  have h := tighten p18.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p19_tight : Tight p19 (6/10) := by
  have h := tighten p19.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p20_tight : Tight p20 (6/10) := by
  have h := tighten p20.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p21_tight : Tight p21 (6/10) := by
  have h := tighten p21.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p22_tight : Tight p22 (6/10) := by
  have h := tighten p22.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

lemma p23_tight : Tight p23 (6/10) := by
  have h := tighten p23.passed (by decide +kernel)
  simpa only [Int.cast_ofNat,Int.cast_one] using h

end Tangential.Certificate.TrialBound
