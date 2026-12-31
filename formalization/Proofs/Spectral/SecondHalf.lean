module
public import Proofs.Spectral.Panel
public import Proofs.Spectral.Tests.W12
public import Proofs.Spectral.Tests.W13
public import Proofs.Spectral.Tests.W14
public import Proofs.Spectral.Tests.W15
public import Proofs.Spectral.Tests.W16
public import Proofs.Spectral.Tests.W17
public import Proofs.Spectral.Tests.W18
public import Proofs.Spectral.Tests.W19
public import Proofs.Spectral.Tests.W20
public import Proofs.Spectral.Tests.W21
public import Proofs.Spectral.Tests.W22
public import Proofs.Spectral.Tests.W23

/-! Real interpretations of the checked numerical comparisons. -/
public noncomputable section
namespace Tangential.Spectral
open Certificate

theorem w12.test : Rect.Test p12 (105486/100000) := by
  exact panel p12.legal w12.form w12.input rfl
    (by rw [Plan.shift,show w12.z = 105486 by rfl,Int.cast_ofNat])

theorem w13.test : Rect.Test p13 (105134/100000) := by
  exact panel p13.legal w13.form w13.input rfl
    (by rw [Plan.shift,show w13.z = 105134 by rfl,Int.cast_ofNat])

theorem w14.test : Rect.Test p14 (110878/100000) := by
  exact panel p14.legal w14.form w14.input rfl
    (by rw [Plan.shift,show w14.z = 110878 by rfl,Int.cast_ofNat])

theorem w15.test : Rect.Test p15 (113502/100000) := by
  exact panel p15.legal w15.form w15.input rfl
    (by rw [Plan.shift,show w15.z = 113502 by rfl,Int.cast_ofNat])

theorem w16.test : Rect.Test p16 (114206/100000) := by
  exact panel p16.legal w16.form w16.input rfl
    (by rw [Plan.shift,show w16.z = 114206 by rfl,Int.cast_ofNat])

theorem w17.test : Rect.Test p17 (112811/100000) := by
  exact panel p17.legal w17.form w17.input rfl
    (by rw [Plan.shift,show w17.z = 112811 by rfl,Int.cast_ofNat])

theorem w18.test : Rect.Test p18 (118561/100000) := by
  exact panel p18.legal w18.form w18.input rfl
    (by rw [Plan.shift,show w18.z = 118561 by rfl,Int.cast_ofNat])

theorem w19.test : Rect.Test p19 (115270/100000) := by
  exact panel p19.legal w19.form w19.input rfl
    (by rw [Plan.shift,show w19.z = 115270 by rfl,Int.cast_ofNat])

theorem w20.test : Rect.Test p20 (117507/100000) := by
  exact panel p20.legal w20.form w20.input rfl
    (by rw [Plan.shift,show w20.z = 117507 by rfl,Int.cast_ofNat])

theorem w21.test : Rect.Test p21 (113145/100000) := by
  exact panel p21.legal w21.form w21.input rfl
    (by rw [Plan.shift,show w21.z = 113145 by rfl,Int.cast_ofNat])

theorem w22.test : Rect.Test p22 (112421/100000) := by
  exact panel p22.legal w22.form w22.input rfl
    (by rw [Plan.shift,show w22.z = 112421 by rfl,Int.cast_ofNat])

theorem w23.test : Rect.Test p23 (102704/100000) := by
  exact panel p23.legal w23.form w23.input rfl
    (by rw [Plan.shift,show w23.z = 102704 by rfl,Int.cast_ofNat])

end Tangential.Spectral
