module
public import Proofs.TailAxis.Scale

/-! Compactness at the moving projection scale by damping the tangential growth. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

variable {ν : ℝ} {F : ℕ → Field}

lemma weighted (hν : 0 < ν) (h : Tilted ν F) :
    ∃ C > 0, ∀ n p, Data.shade ν p.2 * |F n p| ≤ C := by
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  refine ⟨C,hC,fun n p => le_trans (mul_le_mul (Data.shade_le hν p.2) (hb n p)
    (abs_nonneg _) (exp_pos _).le) ?_⟩
  rw [mul_left_comm,← exp_add]
  exact mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (by linarith [abs_nonneg p.1]))

lemma extract (hν : 0 < ν) (h : Higher (Tilted ν) 1 F) :
    ∃ (a : ℕ → ℕ) (f : Field), StrictMono a ∧ Continuous f ∧
      ∀ p, Tendsto (fun n => F (a n) p) atTop (𝓝 (f p)) := by
  let w := Data.shade ν
  have hw : Weight none w ν := Data.shade_weight hν
  let g (n) := transverse w * F n
  obtain ⟨C,hC,hc⟩ := weighted hν h.1.2
  obtain ⟨B,hB,hb⟩ := weighted hν h.2.1.2
  obtain ⟨D,hD,hd⟩ := weighted hν h.2.2.2
  have he (n x) : |g n x| ≤ C := by
    rw [show g n x = w x.2 * F n x from rfl,abs_mul,abs_of_pos (hw.pos _)]
    exact hc _ _
  have hl (n x y) : dist (g n x) (g n y) ≤ (B+(ν*C+D))*dist x y := by
    refine gradient_lip (hw.diff.mul (h.diff n)) (fun t => ?_) (fun t => ?_) x y
    · rw [dx_mul hw.diff (h.diff n),dx_transverse,zero_mul,zero_add,Pi.mul_apply,
        transverse,abs_mul,abs_of_pos (hw.pos _)]
      exact hb n t
    rw [dy_mul hw.diff (h.diff n),dy_transverse,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
      transverse,transverse]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hw.slope t.2) (abs_nonneg _)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hc n t) hν.le))
    rw [abs_mul,abs_of_pos (hw.pos _)]
    exact hd n t
  obtain ⟨a,f,ha,hf,ht⟩ := field_extract he (by positivity : 0 < B+(ν*C+D)) hl
  refine ⟨a,fun p => f p/w p.2,ha,hf.div (hw.smooth.continuous.comp continuous_snd)
    (fun p => (hw.pos p.2).ne'),fun p => ?_⟩
  exact ((ht p).div_const (w p.2)).congr' (Eventually.of_forall fun n =>
    mul_div_cancel_left₀ (F (a n) p) (hw.pos p.2).ne')

lemma reindex {j : ℕ} (h : Higher (Tilted ν) j F) (a : ℕ → ℕ) :
    Higher (Tilted ν) j (F ∘ a) := by
  induction j generalizing F with
  | zero =>
    refine ⟨fun n => h.1 _,fun b hb => ?_⟩
    obtain ⟨C,hC,hc⟩ := h.2 b hb
    exact ⟨C,hC,fun n x => hc _ x⟩
  | succ j ih => exact ⟨ih h.1,ih h.2.1,ih h.2.2⟩

end Tangential.TailAxis

