module
public import Proofs.StressPath.Section

/-! Identification of both endpoint stresses by compactness at
the minimum axis. The period need not converge in this step. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {f g : Field} {u : ℝ}

lemma Cells.Lines.axis_unique (hc : c.Lines) (hf : f = 0 ∨ PositiveCell c.upper f)
    (hg : g = 0 ∨ PositiveCell c.upper g) (ef : EvenZ f) (eg : EvenZ g)
    (hs : c.signal f 0 = c.signal g 0) : f = g := by
  rcases hf with rfl|hf <;> rcases hg with rfl|hg
  · rfl
  · rw [signal_zero] at hs
    exact ((hc.signal_pos hg.1.1.continuous hg.2.1 (a:=0) fun _ => hg.2.2 _).ne hs).elim
  · rw [signal_zero] at hs
    exact ((hc.signal_pos hf.1.1.continuous hf.2.1 (a:=0) fun _ => hf.2.2 _).ne' hs).elim
  exact hc.same_even hf hg ef eg hs

namespace ValleyPath
variable (h : ValleyPath c F P)
include h

lemma endpoint {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝 u)
    (hi : Ioo 0 c.lineValue ∈ l) (hf : f = 0 ∨ PositiveCell c.upper f)
    (ef : EvenZ f) (hu : c.signal f 0 = u) :
    Tendsto (fun v => (F v,c.pathStress F v)) l (𝓝 (f,c.stress f 0)) := by
  by_contra hn
  obtain ⟨S,hS,hs⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨a,ha,hbad⟩ := frequently_iff_seq_forall.mp (hs.and_eventually
    (show ∀ᶠ t in l, t ∈ Ioo 0 c.lineValue from hi))
  have hw (n : ℕ) := h.solution _ (hbad n).2
  obtain ⟨φ,g,hφ,hg,ht⟩ := h.lines.isUpper.extract (F:=fun n => F (a n)) (fun n => (hw n).cell)
  have eg : EvenZ g := by
    intro s z
    have ht' := ht (s,-z)
    simp_rw [fun n => (hw n).even s z] at ht'
    exact tendsto_nhds_unique ht' (ht (s,z))
  have hG : g = 0 ∨ PositiveCell c.upper g := by
    by_cases hz : g = 0
    · exact Or.inl hz
    exact Or.inr (h.lines.isUpper.limit (F:=fun n => F (a (φ n))) (fun n => (hw _).cell) hg ht hz)
  obtain ⟨B,_,hb⟩ := h.lines.isUpper.amplitude_cap
  have hs' := h.lines.signal_limit (F:=fun n => F (a (φ n)))
    (fun n => (hw _).cell.1.1.continuous) (B:=B)
    (fun n x => ((hw _).cell.2.1.le_sup x).trans (hb _ (hw _).cell)) ht 0
  simp_rw [fun n => h.coordinate _ (hbad n).2] at hs'
  have he := h.lines.axis_unique hG hf eg ef
    ((tendsto_nhds_unique hs' ((ha.mono_right hl).comp hφ.tendsto_atTop)).trans hu.symm)
  subst g
  have hv := h.lines.turning_limit (F:=fun n => F (a (φ n))) (fun n => (hw _).cell)
    (fun n => (hw _).even) hf ef ht
  have ht' : Tendsto (fun n => F (a (φ n))) atTop (𝓝 f) := tendsto_pi_nhds.mpr ht
  obtain ⟨n,hn⟩ := ((ht'.prodMk_nhds hv).eventually hS).exists
  exact (hbad (φ n)).1 hn

lemma zero_limit :
    Tendsto (fun v => (F v,c.pathStress F v)) (𝓝[>] 0) (𝓝 (0,0)) := by
  have ht := h.endpoint nhdsWithin_le_nhds (Ioo_mem_nhdsGT h.lines.lineValue_pos)
    (.inl rfl) (fun _ _ => rfl) (c.signal_zero 0)
  simpa only [show c.stress 0 0 = 0 by simp [Cells.stress]] using ht

lemma line_limit :
    Tendsto (fun v => (F v,c.pathStress F v)) (𝓝[<] c.lineValue)
      (𝓝 (liftLine c.w₀,c.HStar)) :=
  h.endpoint nhdsWithin_le_nhds (Ioo_mem_nhdsLT h.lines.lineValue_pos)
    (.inr h.lines.positive_line) (fun _ _ => rfl) rfl

end ValleyPath
end Tangential
