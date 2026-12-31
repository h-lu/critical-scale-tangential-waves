module
public import Proofs.Transfer.Index
public import Proofs.Kernel.Pulse

/-! Every finite-energy pulse, including every translate, has the same
negative count and translation kernel. -/
public noncomputable section
namespace Tangential
variable {c : Cells} {W : Field}

namespace Cells.Lines
variable (hc : c.Lines) (hr : c.RankBounds)
include hc hr

theorem pulse_index (hw : Pulse c.upper W) : Count ℝ (Negative none (c.U W)) 1 := by
  obtain ⟨T,F,f,M,h⟩ := hc.expanding
  obtain ⟨a,rfl⟩ := hc.pulses_translate hr hw (h.pulse hc)
  exact (h.rotate hc a).index hc

theorem pulse_counts (hw : Pulse c.upper W) : IndexKernel none (c.U W) W 1 :=
  ⟨hc.pulse_index hr hw,hc.pulse_kernel hr hw⟩

theorem pulse_statement (hw : Pulse c.upper c.Q) (hz : Centered c.Q) : c.PulseStatement := by
  have he := hw.shape hc.isUpper hz
  exact ⟨hc.isUpper.pulse_iff,fun v =>
    ⟨fun h => hc.pulse_unique hr h.1 hw h.2 hz,fun h => h.symm ▸ And.intro hw hz⟩,
    he.1,he.2,hc.pulse_counts hr hw,fun _ h =>
      ⟨hc.pulses_translate hr h hw,hc.pulse_counts hr h⟩⟩

end Cells.Lines
end Tangential

