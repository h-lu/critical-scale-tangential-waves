module
public import Proofs.TrialBound.FinalSizes

/-! Strict scalar comparisons for the saved panel coefficients. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

lemma p00_large : Large p00 := by unfold Large; decide +kernel
lemma p00_small : Small p00 := by unfold Small; decide +kernel

lemma p01_large : Large p01 := by unfold Large; decide +kernel
lemma p01_small : Small p01 := by unfold Small; decide +kernel
lemma p00_near : Near p00 p01 := by unfold Near; decide +kernel

lemma p02_large : Large p02 := by unfold Large; decide +kernel
lemma p02_small : Small p02 := by unfold Small; decide +kernel
lemma p01_near : Near p01 p02 := by unfold Near; decide +kernel

lemma p03_large : Large p03 := by unfold Large; decide +kernel
lemma p03_small : Small p03 := by unfold Small; decide +kernel
lemma p02_near : Near p02 p03 := by unfold Near; decide +kernel

lemma p04_large : Large p04 := by unfold Large; decide +kernel
lemma p04_small : Small p04 := by unfold Small; decide +kernel
lemma p03_near : Near p03 p04 := by unfold Near; decide +kernel

lemma p05_large : Large p05 := by unfold Large; decide +kernel
lemma p05_small : Small p05 := by unfold Small; decide +kernel
lemma p04_near : Near p04 p05 := by unfold Near; decide +kernel

lemma p06_large : Large p06 := by unfold Large; decide +kernel
lemma p06_small : Small p06 := by unfold Small; decide +kernel
lemma p05_near : Near p05 p06 := by unfold Near; decide +kernel

lemma p07_large : Large p07 := by unfold Large; decide +kernel
lemma p07_small : Small p07 := by unfold Small; decide +kernel
lemma p06_near : Near p06 p07 := by unfold Near; decide +kernel

lemma p08_large : Large p08 := by unfold Large; decide +kernel
lemma p08_small : Small p08 := by unfold Small; decide +kernel
lemma p07_near : Near p07 p08 := by unfold Near; decide +kernel

lemma p09_large : Large p09 := by unfold Large; decide +kernel
lemma p09_small : Small p09 := by unfold Small; decide +kernel
lemma p08_near : Near p08 p09 := by unfold Near; decide +kernel

lemma p10_large : Large p10 := by unfold Large; decide +kernel
lemma p10_small : Small p10 := by unfold Small; decide +kernel
lemma p09_near : Near p09 p10 := by unfold Near; decide +kernel

lemma p11_large : Large p11 := by unfold Large; decide +kernel
lemma p11_small : Small p11 := by unfold Small; decide +kernel
lemma p10_near : Near p10 p11 := by unfold Near; decide +kernel

lemma p12_large : Large p12 := by unfold Large; decide +kernel
lemma p12_small : Small p12 := by unfold Small; decide +kernel
lemma p11_near : Near p11 p12 := by unfold Near; decide +kernel

lemma p13_large : Large p13 := by unfold Large; decide +kernel
lemma p13_small : Small p13 := by unfold Small; decide +kernel
lemma p12_near : Near p12 p13 := by unfold Near; decide +kernel

lemma p14_large : Large p14 := by unfold Large; decide +kernel
lemma p14_small : Small p14 := by unfold Small; decide +kernel
lemma p13_near : Near p13 p14 := by unfold Near; decide +kernel

lemma p15_large : Large p15 := by unfold Large; decide +kernel
lemma p15_small : Small p15 := by unfold Small; decide +kernel
lemma p14_near : Near p14 p15 := by unfold Near; decide +kernel

lemma p16_large : Large p16 := by unfold Large; decide +kernel
lemma p16_small : Small p16 := by unfold Small; decide +kernel
lemma p15_near : Near p15 p16 := by unfold Near; decide +kernel

lemma p17_large : Large p17 := by unfold Large; decide +kernel
lemma p17_small : Small p17 := by unfold Small; decide +kernel
lemma p16_near : Near p16 p17 := by unfold Near; decide +kernel

lemma p18_large : Large p18 := by unfold Large; decide +kernel
lemma p18_small : Small p18 := by unfold Small; decide +kernel
lemma p17_near : Near p17 p18 := by unfold Near; decide +kernel

lemma p19_large : Large p19 := by unfold Large; decide +kernel
lemma p19_small : Small p19 := by unfold Small; decide +kernel
lemma p18_near : Near p18 p19 := by unfold Near; decide +kernel

lemma p20_large : Large p20 := by unfold Large; decide +kernel
lemma p20_small : Small p20 := by unfold Small; decide +kernel
lemma p19_near : Near p19 p20 := by unfold Near; decide +kernel

lemma p21_large : Large p21 := by unfold Large; decide +kernel
lemma p21_small : Small p21 := by unfold Small; decide +kernel
lemma p20_near : Near p20 p21 := by unfold Near; decide +kernel

lemma p22_large : Large p22 := by unfold Large; decide +kernel
lemma p22_small : Small p22 := by unfold Small; decide +kernel
lemma p21_near : Near p21 p22 := by unfold Near; decide +kernel


end Tangential.Certificate.TrialBound
