module
public import Proofs.Form.Instability

/-! Proposition 2.3 with all clauses of the R2 predicate and one fixed cap. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff Topology

theorem Cells.Lines.amplitudeBound {c : Cells} (hc : c.Lines)
    (hp : 0 < c.B₂) (hb : ∀ W, PositiveCell c.upper W → supAbs univ W ≤ c.B₂) :
    c.AmplitudeBound := by
  refine ⟨hp,fun W hw => ⟨hw.amplitude ?_,hb W hw⟩,
    fun _ _ ha hu => hu.semistable hc.isUpper ha,
    fun _ ht hgap _ hu hh => hu.short_period hc.isUpper hb ht hgap hh⟩
  exact fun s => mul_le_mul_of_nonneg_left (hc.isUpper.minimum s) (by norm_num)

theorem exists_lines_bounds :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line) (B₂ : ℝ),
      ∀ (Q : Field) (W : ℝ → Field) (L k : Line),
        let c : Cells := ⟨V,U,a,μ,φ,φplus,Q,W,B₂,L,k⟩
        c.Lines ∧ c.Reduction ∧ c.AmplitudeBound := by
  obtain ⟨V,U,a,μ,φ,φplus,h⟩ := exists_lines
  have hV : IsUpper V := (h 0 0 0 0 0).isUpper
  obtain ⟨B,hp,hb⟩ := hV.amplitude_cap
  refine ⟨V,U,a,μ,φ,φplus,B,fun Q W L k => ?_⟩
  have hc := h Q W B L k
  exact ⟨hc,hc.reduction,hc.amplitudeBound hp hb⟩

theorem exists_cell_bounds :
    ∃ c : Cells, c.Lines ∧ c.Reduction ∧ c.AmplitudeBound := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := exists_lines_bounds
  exact ⟨_,h 0 0 0 0⟩

end Tangential

