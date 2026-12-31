module
public import Proofs.TrialBound.Polynomial
public import Proofs.TrialBound.Sizes
public import Proofs.Spectral.Finish

/-! Identification of the closed frequency ranges and all four margins in Appendix C.1. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.TrialBound
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Spectral
def piece : Fin 24 → Panel :=
  ![p00,p01,p02,p03,p04,p05,p06,p07,
    p08,p09,p10,p11,p12,p13,p14,p15,
    p16,p17,p18,p19,p20,p21,p22,p23]

def U (i : Fin 24) := middle (piece i)

structure Listed (i : Fin 24) (v : Panel) (δ j a : ℝ) : Prop where
  left : v.left = Trials.cut i.succ
  right : v.right = Trials.cut i.castSucc
  gap : δ = Trials.margin i
  legal : v.Legal δ j a
  test : Rect.Test v a
  tight : Tight v δ
  large : Large v
  small : Small v

lemma register {i : Fin 24} {v : Panel} {δ j a : ℝ}
    (h : v.Legal δ j a) (h₁ : Rect.Test v a) (h₂ : Tight v δ)
    (h₃ : Large v) (h₄ : Small v)
    (hl : v.left = Trials.cut i.succ) (hr : v.right = Trials.cut i.castSucc)
    (hd : δ = Trials.margin i) : ∃ δ j a, Listed i v δ j a :=
  ⟨δ,j,a,hl,hr,hd,h,h₁,h₂,h₃,h₄⟩

set_option maxHeartbeats 1500000 in
theorem listed (i : Fin 24) : ∃ δ j a, Listed i (piece i) δ j a := by
  fin_cases i
  · exact register (i:=0) p00.legal w00.test p00_tight p00_large p00_small
      (by change (↑(1613:ℤ):ℝ)/1000 = (1613:ℝ)/1000; norm_num)
      (by change (↑(1620:ℤ):ℝ)/1000 = (1620:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=1) p01.legal w01.test p01_tight p01_large p01_small
      (by change (↑(1605:ℤ):ℝ)/1000 = (1605:ℝ)/1000; norm_num)
      (by change (↑(1613:ℤ):ℝ)/1000 = (1613:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=2) p02.legal w02.test p02_tight p02_large p02_small
      (by change (↑(1595:ℤ):ℝ)/1000 = (1595:ℝ)/1000; norm_num)
      (by change (↑(1605:ℤ):ℝ)/1000 = (1605:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=3) p03.legal w03.test p03_tight p03_large p03_small
      (by change (↑(1580:ℤ):ℝ)/1000 = (1580:ℝ)/1000; norm_num)
      (by change (↑(1595:ℤ):ℝ)/1000 = (1595:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=4) p04.legal w04.test p04_tight p04_large p04_small
      (by change (↑(1560:ℤ):ℝ)/1000 = (1560:ℝ)/1000; norm_num)
      (by change (↑(1580:ℤ):ℝ)/1000 = (1580:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=5) p05.legal w05.test p05_tight p05_large p05_small
      (by change (↑(1535:ℤ):ℝ)/1000 = (1535:ℝ)/1000; norm_num)
      (by change (↑(1560:ℤ):ℝ)/1000 = (1560:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=6) p06.legal w06.test p06_tight p06_large p06_small
      (by change (↑(1500:ℤ):ℝ)/1000 = (1500:ℝ)/1000; norm_num)
      (by change (↑(1535:ℤ):ℝ)/1000 = (1535:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=7) p07.legal w07.test p07_tight p07_large p07_small
      (by change (↑(1455:ℤ):ℝ)/1000 = (1455:ℝ)/1000; norm_num)
      (by change (↑(1500:ℤ):ℝ)/1000 = (1500:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=8) p08.legal w08.test p08_tight p08_large p08_small
      (by change (↑(1400:ℤ):ℝ)/1000 = (1400:ℝ)/1000; norm_num)
      (by change (↑(1455:ℤ):ℝ)/1000 = (1455:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=9) p09.legal w09.test p09_tight p09_large p09_small
      (by change (↑(1340:ℤ):ℝ)/1000 = (1340:ℝ)/1000; norm_num)
      (by change (↑(1400:ℤ):ℝ)/1000 = (1400:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=10) p10.legal w10.test p10_tight p10_large p10_small
      (by change (↑(1260:ℤ):ℝ)/1000 = (1260:ℝ)/1000; norm_num)
      (by change (↑(1340:ℤ):ℝ)/1000 = (1340:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=11) p11.legal w11.test p11_tight p11_large p11_small
      (by change (↑(1160:ℤ):ℝ)/1000 = (1160:ℝ)/1000; norm_num)
      (by change (↑(1260:ℤ):ℝ)/1000 = (1260:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=12) p12.legal w12.test p12_tight p12_large p12_small
      (by change (↑(1060:ℤ):ℝ)/1000 = (1060:ℝ)/1000; norm_num)
      (by change (↑(1160:ℤ):ℝ)/1000 = (1160:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=13) p13.legal w13.test p13_tight p13_large p13_small
      (by change (↑(960:ℤ):ℝ)/1000 = (960:ℝ)/1000; norm_num)
      (by change (↑(1060:ℤ):ℝ)/1000 = (1060:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=14) p14.legal w14.test p14_tight p14_large p14_small
      (by change (↑(860:ℤ):ℝ)/1000 = (860:ℝ)/1000; norm_num)
      (by change (↑(960:ℤ):ℝ)/1000 = (960:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=15) p15.legal w15.test p15_tight p15_large p15_small
      (by change (↑(770:ℤ):ℝ)/1000 = (770:ℝ)/1000; norm_num)
      (by change (↑(860:ℤ):ℝ)/1000 = (860:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=16) p16.legal w16.test p16_tight p16_large p16_small
      (by change (↑(690:ℤ):ℝ)/1000 = (690:ℝ)/1000; norm_num)
      (by change (↑(770:ℤ):ℝ)/1000 = (770:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=17) p17.legal w17.test p17_tight p17_large p17_small
      (by change (↑(620:ℤ):ℝ)/1000 = (620:ℝ)/1000; norm_num)
      (by change (↑(690:ℤ):ℝ)/1000 = (690:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=18) p18.legal w18.test p18_tight p18_large p18_small
      (by change (↑(550:ℤ):ℝ)/1000 = (550:ℝ)/1000; norm_num)
      (by change (↑(620:ℤ):ℝ)/1000 = (620:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=19) p19.legal w19.test p19_tight p19_large p19_small
      (by change (↑(490:ℤ):ℝ)/1000 = (490:ℝ)/1000; norm_num)
      (by change (↑(550:ℤ):ℝ)/1000 = (550:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=20) p20.legal w20.test p20_tight p20_large p20_small
      (by change (↑(435:ℤ):ℝ)/1000 = (435:ℝ)/1000; norm_num)
      (by change (↑(490:ℤ):ℝ)/1000 = (490:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=21) p21.legal w21.test p21_tight p21_large p21_small
      (by change (↑(390:ℤ):ℝ)/1000 = (390:ℝ)/1000; norm_num)
      (by change (↑(435:ℤ):ℝ)/1000 = (435:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=22) p22.legal w22.test p22_tight p22_large p22_small
      (by change (↑(350:ℤ):ℝ)/1000 = (350:ℝ)/1000; norm_num)
      (by change (↑(390:ℤ):ℝ)/1000 = (390:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])
  · exact register (i:=23) p23.legal w23.test p23_tight p23_large p23_small
      (by change (↑(320:ℤ):ℝ)/1000 = (320:ℝ)/1000; norm_num)
      (by change (↑(350:ℤ):ℝ)/1000 = (350:ℝ)/1000; norm_num)
      (by norm_num [Trials.margin])

theorem adjacent (i j : Fin 24) (h : i.val+1 = j.val) : Near (piece i) (piece j) := by
  have hj : j = i+1 := by omega
  subst j
  fin_cases i
  · exact p00_near
  · exact p01_near
  · exact p02_near
  · exact p03_near
  · exact p04_near
  · exact p05_near
  · exact p06_near
  · exact p07_near
  · exact p08_near
  · exact p09_near
  · exact p10_near
  · exact p11_near
  · exact p12_near
  · exact p13_near
  · exact p14_near
  · exact p15_near
  · exact p16_near
  · exact p17_near
  · exact p18_near
  · exact p19_near
  · exact p20_near
  · exact p21_near
  · exact p22_near
  · exact False.elim ((by decide : ¬ (23:ℕ)+1 = ((23:Fin 24)+1).val) h)

end Tangential.Certificate.TrialBound
