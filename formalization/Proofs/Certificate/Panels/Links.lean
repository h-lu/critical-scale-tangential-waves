module
public import Proofs.Certificate.Join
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

/-! Checks for all interior joins and the angular boundary at k = .32. -/
public section
namespace Tangential.Certificate

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem p00.next : p00.join p01 = true := by decide +kernel
theorem p01.next : p01.join p02 = true := by decide +kernel
theorem p02.next : p02.join p03 = true := by decide +kernel
theorem p03.next : p03.join p04 = true := by decide +kernel
theorem p04.next : p04.join p05 = true := by decide +kernel
theorem p05.next : p05.join p06 = true := by decide +kernel
theorem p06.next : p06.join p07 = true := by decide +kernel
theorem p07.next : p07.join p08 = true := by decide +kernel
theorem p08.next : p08.join p09 = true := by decide +kernel
theorem p09.next : p09.join p10 = true := by decide +kernel
theorem p10.next : p10.join p11 = true := by decide +kernel
theorem p11.next : p11.join p12 = true := by decide +kernel
theorem p12.next : p12.join p13 = true := by decide +kernel
theorem p13.next : p13.join p14 = true := by decide +kernel
theorem p14.next : p14.join p15 = true := by decide +kernel
theorem p15.next : p15.join p16 = true := by decide +kernel
theorem p16.next : p16.join p17 = true := by decide +kernel
theorem p17.next : p17.join p18 = true := by decide +kernel
theorem p18.next : p18.join p19 = true := by decide +kernel
theorem p19.next : p19.join p20 = true := by decide +kernel
theorem p20.next : p20.join p21 = true := by decide +kernel
theorem p21.next : p21.join p22 = true := by decide +kernel
theorem p22.next : p22.join p23 = true := by decide +kernel

theorem p23.end_ok : p23.terminal = true := by decide +kernel

end Tangential.Certificate
