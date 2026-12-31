module
public import Proofs.Continuation.Family

/-! The open set of scalar minima. The coordinate is independent
of the period and the choice of a graph frame. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {c : Cells} {W Y : Field} {T L : ℝ}

structure Valley (c : Cells) (W : Field) (T : ℝ) : Prop extends AxisOrbit c W T where
  order : c.signal W 0 < c.signal W (T/2)

def Cells.troughs (c : Cells) := {u : ℝ | ∃ W T, Valley c W T ∧ c.signal W 0 = u}

lemma Cycle.valley (h : Cycle c W T) (hc : c.Lines) : Valley c (shift W (T/2)) T := by
  refine ⟨h.axis.half,?_⟩
  have he := h.least.2.1.signal hc 0
  rw [zero_add] at he
  rw [hc.signal_shift,hc.signal_shift,zero_add,add_halves,he]
  exact h.order

namespace Valley
variable (h : Valley c W T) (hc : c.Lines)
include h hc

lemma cycle : Cycle c (shift W (T/2)) T := by
  refine ⟨h.cell.shift _,h.least.shift _,h.even.shift_half h.least.2.1,?_⟩
  have he := h.least.2.1.signal hc 0
  rw [zero_add] at he
  rw [hc.signal_shift,hc.signal_shift,zero_add,add_halves,he]
  exact h.order

lemma strict : StrictMonoOn (c.signal W) (Icc 0 (T/2)) :=
  (hc.signal_diff h.cell).continuous.continuousOn.strictMonoOn_of_injOn_Icc
    (half_pos h.least.1).le h.order.le (h.least.signal_inj hc h.cell h.even)

lemma unique (k : Valley c Y L) (hs : c.signal W 0 = c.signal Y 0) : W = Y ∧ T = L := by
  have he := hc.same_even h.cell k.cell h.even k.even hs
  subst Y
  exact ⟨rfl,h.least.unique k.least⟩

lemma pos : 0 < c.signal W 0 :=
  hc.signal_pos h.cell.1.1.continuous h.cell.2.1 (fun _ => h.cell.2.2 _)

lemma ne_line : c.signal W 0 ≠ c.lineValue := by
  intro he
  have hw := hc.same_even h.cell hc.positive_line h.even (fun _ _ => rfl) he
  have hn := h.order
  rw [hw] at hn
  exact lt_irrefl _ hn

omit hc in
lemma mem : c.signal W 0 ∈ c.troughs := ⟨W,T,h,rfl⟩

end Valley

lemma Galerkin.Frame.AxisRoot.valleys {b : Frame c T} (h : Valley c W T)
    {g : ℝ → ℝ × H T} (hg : b.AxisRoot h.toAxisOrbit g) :
    ∀ᶠ u in 𝓝 (c.signal W 0), Valley c (b.orbitAt (g u)) (T/(g u).1) ∧
      c.signal (b.orbitAt (g u)) 0 = u := by
  filter_upwards [hg.solutions,tendsto_id.eventually_lt hg.half_limit h.order] with u hu hh
  exact ⟨⟨hu.2.1,hu.2.2.trans_lt hh⟩,hu.2.2⟩

theorem Cells.Lines.troughs_open (hc : c.Lines) : IsOpen c.troughs := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨W,T,h,rfl⟩
  obtain ⟨b⟩ := frame hc h.least.1
  obtain ⟨g,hg⟩ := b.axis_root h.toAxisOrbit
  filter_upwards [hg.valleys h] with u hu
  exact ⟨_,_,hu⟩

end Tangential
