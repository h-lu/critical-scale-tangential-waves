module
public import Proofs.Limit.Optimal

/-! A variational family at all periods beyond the lower line threshold.
The second variation is stated on the full weak form space. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin
variable {c : Cells} {T : ℝ} {W : Field}

structure Variational (V : Line) (T : ℝ) (W : Field) : Prop where
  cell : PositiveCell V W
  allowed : Allowed (some T) W
  pos : 0 < cubic T W
  comparison : ∀ v, CellForm (some T) v → L2Cell (some T) (v.1*v.1) →
    cubic T W * cubic T v.1 ^ 2 ≤ cellQ (some T) (liftLine V) v ^ 3
  second : ∀ v, CellForm (some T) v →
    0 ≤ cubic T W * cellQ (some T) (liftLine V-W) v + pair (some T) v.1 (W*W) ^ 2

theorem Galerkin.Maximizers.variational {f : Field} {F : ℕ → Field} {s : ℕ → Finset Index}
    {b : Frame c T} (h : Maximizers b s F f) : Variational c.upper T (rescaled T f) := by
  have hm := h.positive
  refine ⟨h.positive_cell,h.allowed,by rw [h.cubic_value]; positivity,fun _ => h.optimal,?_⟩
  intro v hv
  change 0 ≤ cubic T (rescaled T f)*cellQ (some T) (c.U (rescaled T f)) v + _
  rw [h.cubic_value,shift_form b.lines h.positive_cell hv,rescaled,tri_smul,
    smul_mul_assoc,mul_smul_comm,pair_smul_right,pair_smul_right,pair_comm]
  have he := h.quadratic v hv
  change 0 ≤ _ + ((cubic T f)⁻¹ * ((cubic T f)⁻¹ * tri T f f v.1)) ^ 2
  field_simp
  linarith only [he]

theorem Cells.Lines.variational (hc : c.Lines) (ht : c.LStar < T) :
    ∃ W, Variational c.upper T W ∧ Varies W ∧ Count ℝ (Negative (some T) (c.U W)) 1 := by
  obtain ⟨b⟩ := frame hc (hc.LStar_pos.trans ht)
  obtain ⟨s,F,f,h⟩ := b.exists_maximizers
  exact ⟨_,h.variational,hc.varies_of_index ht h.positive_cell h.index,h.index⟩

end Tangential

