module
public import Proofs.Spectral.FirstHalf
public import Proofs.Spectral.SecondHalf

/-! The second level throughout the closed panels and in every
longer period. Only the connection at k = 1.62 is still required. -/
public noncomputable section
namespace Tangential.Spectral
open Certificate Galerkin
variable {c : Cells} {F : ℝ → Field} {P : Line} {m : Frame c tau}

theorem spectrum (hc : c.Lines) : Spectrum c.upper :=
  ⟨w00.test.spectral hc p00.legal,
   w01.test.spectral hc p01.legal,
   w02.test.spectral hc p02.legal,
   w03.test.spectral hc p03.legal,
   w04.test.spectral hc p04.legal,
   w05.test.spectral hc p05.legal,
   w06.test.spectral hc p06.legal,
   w07.test.spectral hc p07.legal,
   w08.test.spectral hc p08.legal,
   w09.test.spectral hc p09.legal,
   w10.test.spectral hc p10.legal,
   w11.test.spectral hc p11.legal,
   w12.test.spectral hc p12.legal,
   w13.test.spectral hc p13.legal,
   w14.test.spectral hc p14.legal,
   w15.test.spectral hc p15.legal,
   w16.test.spectral hc p16.legal,
   w17.test.spectral hc p17.legal,
   w18.test.spectral hc p18.legal,
   w19.test.spectral hc p19.legal,
   w20.test.spectral hc p20.legal,
   w21.test.spectral hc p21.legal,
   w22.test.spectral hc p22.legal,
   w23.test.spectral hc p23.legal⟩

theorem last (hc : c.Lines) : LastGap c.upper := by
  have h := w23.test.long hc p23.legal p23.end_ok
  rw [last_k] at h
  exact h

theorem period_of_entry (hp : ValleyPath c F P) (he : Entry m F P) :
    ∀ H ∈ Set.Ioo 0 c.HStar, deriv (c.lengthH F P) H < 0 :=
  Certificate.period hp (spectrum hp.lines) (last hp.lines) he

end Tangential.Spectral
