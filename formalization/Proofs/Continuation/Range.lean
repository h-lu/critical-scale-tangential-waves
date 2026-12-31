module
public import Proofs.Continuation.Closure

/-! Global continuation by minimum Gaussian average on an exact
interval. This parameter runs from zero to the lower-line average. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Galerkin
open scoped Topology
variable {c : Cells} {W : Field} {T u : ℝ}

theorem Cells.Lines.troughs_eq (hc : c.Lines) : c.troughs = Ioo 0 c.lineValue := by
  apply Subset.antisymm
  · rintro _ ⟨W,T,h,rfl⟩
    refine ⟨h.pos hc,lt_of_le_of_ne (le_of_not_gt ?_) (h.ne_line hc)⟩
    intro he
    have hs : Ioi c.lineValue ⊆ c.troughs :=
      isPreconnected_Ioi.subset_of_closure_inter_subset hc.troughs_open ⟨_,he,h.mem⟩
        (fun x hx => hc.troughs_boundary hx.1
          (hc.lineValue_pos.trans (mem_Ioi.mp hx.2)).ne' (mem_Ioi.mp hx.2).ne')
    exact not_bddAbove_Ioi _ (hc.troughs_bdd.mono hs)
  obtain ⟨T,W,_,_,h,hl,_⟩ := hc.small_orbit one_pos
  have hv := (h.cycle hc).valley hc
  rw [← show c.signal (shift W (T/2)) 0 = c.signal W (T/2) by rw [hc.signal_shift,zero_add]] at hl
  exact isPreconnected_Ioo.subset_of_closure_inter_subset hc.troughs_open
    ⟨_,⟨hv.pos hc,hl⟩,hv.mem⟩ (fun _ hx => hc.troughs_boundary hx.1 hx.2.1.ne' hx.2.2.ne)

lemma Valley.mem_interval (h : Valley c W T) (hc : c.Lines) :
    c.signal W 0 ∈ Ioo 0 c.lineValue := hc.troughs_eq ▸ h.mem

lemma Cycle.mem_interval (h : Cycle c W T) (hc : c.Lines) :
    c.signal W (T/2) ∈ Ioo 0 c.lineValue := by
  simpa only [hc.signal_shift,zero_add] using (h.valley hc).mem_interval hc

structure ValleyPath (c : Cells) (F : ℝ → Field) (P : Line) : Prop where
  lines : c.Lines
  solution : ∀ u ∈ Ioo 0 c.lineValue, Valley c (F u) (P u)
  coordinate : ∀ u ∈ Ioo 0 c.lineValue, c.signal (F u) 0 = u

theorem Cells.Lines.valley_path (hc : c.Lines) : ∃ F P, ValleyPath c F P := by
  have hs (u) (hu : u ∈ Ioo 0 c.lineValue) : ∃ W T, Valley c W T ∧ c.signal W 0 = u := by
    rwa [← hc.troughs_eq] at hu
  choose! F P h using hs
  exact ⟨F,P,hc,fun u hu => (h u hu).1,fun u hu => (h u hu).2⟩

namespace ValleyPath
variable {F : ℝ → Field} {P : Line} (h : ValleyPath c F P)
include h

lemma reaches (hw : Valley c W T) : F (c.signal W 0) = W ∧ P (c.signal W 0) = T :=
  (h.solution _ (hw.mem_interval h.lines)).unique h.lines hw
    (h.coordinate _ (hw.mem_interval h.lines))

lemma chart (hu : u ∈ Ioo 0 c.lineValue) (b : Frame c (P u)) :
    ∃ g : ℝ → ℝ × H (P u), b.AxisRoot (h.solution u hu).toAxisOrbit g ∧
      AnalyticAt ℝ g u ∧ (g u).1 = 1 ∧
      ∀ᶠ v in 𝓝 u, 0 < (g v).1 ∧ F v = b.orbitAt (g v) ∧ P v = P u/(g v).1 := by
  obtain ⟨g,hg⟩ := b.axis_root (h.solution u hu).toAxisOrbit
  have he := h.coordinate u hu
  have ha := hg.analytic
  have hv := hg.value
  rw [he] at ha hv
  refine ⟨g,hg,ha,by rw [hv],?_⟩
  have hs := (hg.valleys (h.solution u hu)).and hg.solutions
  rw [he] at hs
  filter_upwards [hs] with v hv
  have hv' := h.reaches hv.1.1
  rw [hv.1.2] at hv'
  exact ⟨hv.2.1,hv'⟩

lemma analytic_period (hu : u ∈ Ioo 0 c.lineValue) : AnalyticAt ℝ P u := by
  obtain ⟨b⟩ := frame h.lines (h.solution _ hu).least.1
  obtain ⟨g,hg,_,_,he⟩ := h.chart hu b
  have ht := hg.length
  rw [h.coordinate _ hu] at ht
  exact ht.congr (he.mono fun _ e => e.2.2.symm)

end ValleyPath
end Tangential
