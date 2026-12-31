module
public import Proofs.Spectral.Panel
public import Proofs.Spectral.Tests.W00
public import Proofs.Spectral.Tests.W01
public import Proofs.Spectral.Tests.W02
public import Proofs.Spectral.Tests.W03
public import Proofs.Spectral.Tests.W04
public import Proofs.Spectral.Tests.W05
public import Proofs.Spectral.Tests.W06
public import Proofs.Spectral.Tests.W07
public import Proofs.Spectral.Tests.W08
public import Proofs.Spectral.Tests.W09
public import Proofs.Spectral.Tests.W10
public import Proofs.Spectral.Tests.W11

/-! Real interpretations of the checked numerical comparisons. -/
public noncomputable section
namespace Tangential.Spectral
open Certificate

theorem w00.test : Rect.Test p00 (19459/100000) := by
  exact panel p00.legal (Plan.ready_direct w00.form) w00.input rfl
    (by rw [Plan.shift,show w00.z = 19459 by rfl,Int.cast_ofNat])

theorem w01.test : Rect.Test p01 (20037/100000) := by
  exact panel p01.legal (Plan.ready_direct w01.form) w01.input rfl
    (by rw [Plan.shift,show w01.z = 20037 by rfl,Int.cast_ofNat])

theorem w02.test : Rect.Test p02 (21666/100000) := by
  exact panel p02.legal (Plan.ready_direct w02.form) w02.input rfl
    (by rw [Plan.shift,show w02.z = 21666 by rfl,Int.cast_ofNat])

theorem w03.test : Rect.Test p03 (26155/100000) := by
  exact panel p03.legal (Plan.ready_direct w03.form) w03.input rfl
    (by rw [Plan.shift,show w03.z = 26155 by rfl,Int.cast_ofNat])

theorem w04.test : Rect.Test p04 (39607/100000) := by
  exact panel p04.legal (Plan.ready_direct w04.form) w04.input rfl
    (by rw [Plan.shift,show w04.z = 39607 by rfl,Int.cast_ofNat])

theorem w05.test : Rect.Test p05 (42213/100000) := by
  exact panel p05.legal (Plan.ready_direct w05.form) w05.input rfl
    (by rw [Plan.shift,show w05.z = 42213 by rfl,Int.cast_ofNat])

theorem w06.test : Rect.Test p06 (48114/100000) := by
  exact panel p06.legal w06.form w06.input rfl
    (by rw [Plan.shift,show w06.z = 48114 by rfl,Int.cast_ofNat])

theorem w07.test : Rect.Test p07 (52419/100000) := by
  exact panel p07.legal w07.form w07.input rfl
    (by rw [Plan.shift,show w07.z = 52419 by rfl,Int.cast_ofNat])

theorem w08.test : Rect.Test p08 (75546/100000) := by
  exact panel p08.legal w08.form w08.input rfl
    (by rw [Plan.shift,show w08.z = 75546 by rfl,Int.cast_ofNat])

theorem w09.test : Rect.Test p09 (75002/100000) := by
  exact panel p09.legal w09.form w09.input rfl
    (by rw [Plan.shift,show w09.z = 75002 by rfl,Int.cast_ofNat])

theorem w10.test : Rect.Test p10 (82605/100000) := by
  exact panel p10.legal w10.form w10.input rfl
    (by rw [Plan.shift,show w10.z = 82605 by rfl,Int.cast_ofNat])

theorem w11.test : Rect.Test p11 (88692/100000) := by
  exact panel p11.legal w11.form w11.input rfl
    (by rw [Plan.shift,show w11.z = 88692 by rfl,Int.cast_ofNat])

end Tangential.Spectral
