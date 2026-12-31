module
public import Proofs.Certificate.Legal
public import Proofs.Certificate.Panels.P00
public import Proofs.Certificate.Panels.P01
public import Proofs.Certificate.Panels.P02
public import Proofs.Certificate.Panels.P03
public import Proofs.Certificate.Panels.P04
public import Proofs.Certificate.Panels.P05
public import Proofs.Certificate.Panels.P06
public import Proofs.Certificate.Panels.P07
public import Proofs.Certificate.Panels.P08
public import Proofs.Certificate.Panels.P09
public import Proofs.Certificate.Panels.P10
public import Proofs.Certificate.Panels.P11
public import Proofs.Certificate.Panels.P12
public import Proofs.Certificate.Panels.P13
public import Proofs.Certificate.Panels.P14
public import Proofs.Certificate.Panels.P15
public import Proofs.Certificate.Panels.P16
public import Proofs.Certificate.Panels.P17
public import Proofs.Certificate.Panels.P18
public import Proofs.Certificate.Panels.P19
public import Proofs.Certificate.Panels.P20
public import Proofs.Certificate.Panels.P21
public import Proofs.Certificate.Panels.P22
public import Proofs.Certificate.Panels.P23

/-! Real uniform inequalities over all 24 panels. -/
public noncomputable section
namespace Tangential.Certificate

theorem p00.legal : p00.Legal (1/10) 1 (19459/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p00.passed.legal

theorem p01.legal : p01.Legal (1/10) 1 (20037/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p01.passed.legal

theorem p02.legal : p02.Legal (1/10) 1 (21666/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p02.passed.legal

theorem p03.legal : p03.Legal (1/10) 1 (26155/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p03.passed.legal

theorem p04.legal : p04.Legal (2/10) 1 (39607/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p04.passed.legal

theorem p05.legal : p05.Legal (2/10) 1 (42213/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p05.passed.legal

theorem p06.legal : p06.Legal (2/10) 1 (48114/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p06.passed.legal

theorem p07.legal : p07.Legal (2/10) 1 (52419/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p07.passed.legal

theorem p08.legal : p08.Legal (4/10) 1 (75546/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p08.passed.legal

theorem p09.legal : p09.Legal (4/10) 1 (75002/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p09.passed.legal

theorem p10.legal : p10.Legal (4/10) 1 (82605/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p10.passed.legal

theorem p11.legal : p11.Legal (4/10) 1 (88692/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p11.passed.legal

theorem p12.legal : p12.Legal (6/10) 2 (105486/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p12.passed.legal

theorem p13.legal : p13.Legal (6/10) 2 (105134/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p13.passed.legal

theorem p14.legal : p14.Legal (6/10) 2 (110878/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p14.passed.legal

theorem p15.legal : p15.Legal (6/10) 2 (113502/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p15.passed.legal

theorem p16.legal : p16.Legal (6/10) 2 (114206/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p16.passed.legal

theorem p17.legal : p17.Legal (6/10) 2 (112811/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p17.passed.legal

theorem p18.legal : p18.Legal (6/10) 2 (118561/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p18.passed.legal

theorem p19.legal : p19.Legal (6/10) 2 (115270/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p19.passed.legal

theorem p20.legal : p20.Legal (6/10) 2 (117507/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p20.passed.legal

theorem p21.legal : p21.Legal (6/10) 2 (113145/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p21.passed.legal

theorem p22.legal : p22.Legal (6/10) 2 (112421/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p22.passed.legal

theorem p23.legal : p23.Legal (6/10) 2 (102704/100000) := by
  simpa only [Int.cast_ofNat,Int.cast_one] using p23.passed.legal

end Tangential.Certificate
