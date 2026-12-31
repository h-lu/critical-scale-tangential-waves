module
public import Proofs.Long.Slope
public import Proofs.PulseFull
public import Waves.Normal

/-! Continuation and exhaustion in the stress coordinate. These
results make no assumption about injectivity of the period map. -/
public noncomputable section
namespace Tangential
open Set
variable {c : Cells} {F : ℝ → Field} {P : Line}

namespace ValleyPath
variable (h : ValleyPath c F P) (hq : c.PulseStatement)
include h hq

theorem by_stress :
    ({ c with L := c.lengthH F P } : Cells).ByStress (c.centerH F P) := by
  have hc := h.lines
  refine ⟨hc.hStar_pos,hc.hStar_value,hc.stress_constant,hc.pulse_stress,?_,?_,
    h.length_analytic,h.analytic_angles,h.length_zero,h.length_line,hc.above_star,
    hq.2.1,hc.long_approx hq,h.slope_zero hq,h.slope_line⟩
  · intro H hH
    obtain ⟨hw,he⟩ := h.waveH hH
    refine ⟨hw,hw.least,he,fun W L hW hs => ?_⟩
    have hh := (h.all_waves hW).2
    change c.stress W 0 = H at hs
    rw [hs] at hh
    exact hh
  intro W L hw
  exact ⟨_,h.all_waves hw⟩

theorem exhaustion : c.StressExhaustion (c.centerH F P) := by
  intro W hw
  rcases h.lines.orbit_alternatives hw with hh|hp|⟨T,ht,_⟩
  · exact Or.inl hh
  · exact Or.inr (Or.inl ((hq.2.2.2.2.2 _ hp).1))
  obtain ⟨Z,hz,ha⟩ := ht.center_cycle h.lines hw
  obtain ⟨hi,he,_⟩ := h.all_waves (hz.wave h.lines)
  rw [he] at ha
  exact Or.inr (Or.inr ⟨_,hi,ha⟩)

end ValleyPath

theorem exists_stress_family :
    ∃ (c : Cells) (family : ℝ → Field), c.Lines ∧ c.Reduction ∧ c.AmplitudeBound ∧
      c.PulseStatement ∧ c.ByStress family ∧ c.StressExhaustion family := by
  obtain ⟨V,U,a,μ,φ,φplus,B,Q,hh⟩ := exists_lines_pulse
  let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,0,B,0,0⟩
  obtain ⟨hc,hr,ha,hq⟩ := hh 0 0 0
  obtain ⟨F,P,h⟩ := hc.valley_path
  exact ⟨{c with L := c.lengthH F P},c.centerH F P,hc,hr,ha,hq,h.by_stress hq,h.exhaustion hq⟩

theorem Support.continuation : ∃ (c : Cells) (family : ℝ → Field), c.Lines ∧
    c.Reduction ∧ c.ByStress family := by
  obtain ⟨c,f,hc,hr,_,_,hs,_⟩ := exists_stress_family
  exact ⟨c,f,hc,hr,hs⟩

theorem Support.exhaustion : ∃ (c : Cells) (family : ℝ → Field), c.Lines ∧
    c.ByStress family ∧ c.StressExhaustion family := by
  obtain ⟨c,f,hc,_,_,_,hs,he⟩ := exists_stress_family
  exact ⟨c,f,hc,hs,he⟩

end Tangential
