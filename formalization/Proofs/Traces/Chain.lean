module
public import Proofs.Traces.Link
public import Proofs.Certificate.Panels.All
public import Proofs.Certificate.Panels.Links

/-! Concatenate the 24 analytic interval arguments in decreasing
frequency. The gaps are the remaining input on these intervals. -/
public noncomputable section
namespace Tangential.Certificate
open PeriodLaw Galerkin

structure Spectrum (V : Line) : Prop where
  panel00 : p00.Spectral V (1/10)
  panel01 : p01.Spectral V (1/10)
  panel02 : p02.Spectral V (1/10)
  panel03 : p03.Spectral V (1/10)
  panel04 : p04.Spectral V (2/10)
  panel05 : p05.Spectral V (2/10)
  panel06 : p06.Spectral V (2/10)
  panel07 : p07.Spectral V (2/10)
  panel08 : p08.Spectral V (4/10)
  panel09 : p09.Spectral V (4/10)
  panel10 : p10.Spectral V (4/10)
  panel11 : p11.Spectral V (4/10)
  panel12 : p12.Spectral V (6/10)
  panel13 : p13.Spectral V (6/10)
  panel14 : p14.Spectral V (6/10)
  panel15 : p15.Spectral V (6/10)
  panel16 : p16.Spectral V (6/10)
  panel17 : p17.Spectral V (6/10)
  panel18 : p18.Spectral V (6/10)
  panel19 : p19.Spectral V (6/10)
  panel20 : p20.Spectral V (6/10)
  panel21 : p21.Spectral V (6/10)
  panel22 : p22.Spectral V (6/10)
  panel23 : p23.Spectral V (6/10)

theorem Spectrum.chain {c : Cells} {F : ℝ → Field} {P : Line} {m : Frame c tau}
    (h : Spectrum c.upper) (hp : ValleyPath c F P)
    (h₀ : Located m F P (1620/1000) (p00.legal.curve (-1)) (1/10/4)) :
    Located m F P (320/1000) (p23.legal.curve 1) (6/10/6) := by
  have r00 := p00.legal.descend hp h.panel00 h₀
  have r01 := p00.legal.step p01.legal hp h.panel01 p00.next rfl (by norm_num) r00
  have r02 := p01.legal.step p02.legal hp h.panel02 p01.next rfl (by norm_num) r01
  have r03 := p02.legal.step p03.legal hp h.panel03 p02.next rfl (by norm_num) r02
  have r04 := p03.legal.step p04.legal hp h.panel04 p03.next rfl (by norm_num) r03
  have r05 := p04.legal.step p05.legal hp h.panel05 p04.next rfl (by norm_num) r04
  have r06 := p05.legal.step p06.legal hp h.panel06 p05.next rfl (by norm_num) r05
  have r07 := p06.legal.step p07.legal hp h.panel07 p06.next rfl (by norm_num) r06
  have r08 := p07.legal.step p08.legal hp h.panel08 p07.next rfl (by norm_num) r07
  have r09 := p08.legal.step p09.legal hp h.panel09 p08.next rfl (by norm_num) r08
  have r10 := p09.legal.step p10.legal hp h.panel10 p09.next rfl (by norm_num) r09
  have r11 := p10.legal.step p11.legal hp h.panel11 p10.next rfl (by norm_num) r10
  have r12 := p11.legal.step p12.legal hp h.panel12 p11.next rfl (by norm_num) r11
  have r13 := p12.legal.step p13.legal hp h.panel13 p12.next rfl (by norm_num) r12
  have r14 := p13.legal.step p14.legal hp h.panel14 p13.next rfl (by norm_num) r13
  have r15 := p14.legal.step p15.legal hp h.panel15 p14.next rfl (by norm_num) r14
  have r16 := p15.legal.step p16.legal hp h.panel16 p15.next rfl (by norm_num) r15
  have r17 := p16.legal.step p17.legal hp h.panel17 p16.next rfl (by norm_num) r16
  have r18 := p17.legal.step p18.legal hp h.panel18 p17.next rfl (by norm_num) r17
  have r19 := p18.legal.step p19.legal hp h.panel19 p18.next rfl (by norm_num) r18
  have r20 := p19.legal.step p20.legal hp h.panel20 p19.next rfl (by norm_num) r19
  have r21 := p20.legal.step p21.legal hp h.panel21 p20.next rfl (by norm_num) r20
  have r22 := p21.legal.step p22.legal hp h.panel22 p21.next rfl (by norm_num) r21
  have r23 := p22.legal.step p23.legal hp h.panel23 p22.next rfl (by norm_num) r22
  exact r23

end Tangential.Certificate
