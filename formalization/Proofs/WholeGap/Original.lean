module
public import Proofs.WholeGap.Tile

/-! Coercivity on the covering plane for the unscaled cells, including both line limits. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap
open Deformation

variable {c : Cells} {W X U : Field} {l a : ℝ}

lemma Whole.mono {d : ℝ} (h : Whole a U X) (hd : d ≤ a) : Whole d U X :=
  fun _ hv ho => (mul_le_mul_of_nonneg_right hd (CellForm.mass_nonneg _ _)).trans (h _ hv ho)

lemma upper (hc : c.Lines) (v : Jet) (hv : CellForm none v) :
    c.v₀ * cellMass none v ≤ cellQ none (c.U 0) v := by
  have hh : c.U 0 = liftLine c.upper := sub_zero _
  rw [hh,q_eq,cellMass,sqMass,← integral_const_mul]
  apply integral_mono (hv.int_mass.const_mul _) (hv.int_density hc.1.lift)
  intro p
  have he : c.v₀ ≤ 2*c.upper p.1 := mul_le_mul_of_nonneg_left (hc.isUpper.minimum _) two_pos.le
  simp only [density,liftLine,one_mul]
  exact le_add_of_nonneg_of_le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

lemma periodic (hc : c.Planar) (hw : Wave c.upper W (2*l))
    (h : SmallGap.Half l (dy W) (c.U W) a) : Whole a (c.U W) (dy W) := by
  have hf := facts hc hw
  refine period (b:=-1) hf.pos hf.matched hf.per hf.mode.allowed.2
    (reflect_eq hf.sym hf.per) (fun p => ?_) h
  have he := congrFun hf.mode.allowed.2 (p.1,-p.2)
  simp only [shift,hf.odd] at he
  simp only [R,sub_eq_neg_add,he,neg_one_mul,neg_neg]

lemma pulse (hc : c.Planar)
    (h : ∀ v, CellForm none v → Orth Ends.H (dy c.Q) v.1 →
      a * sqMass Ends.H v.1 ≤ Q Ends.H (c.U c.Q) v) : Whole a (c.U c.Q) (dy c.Q) := by
  have hq := hc.2.2.2.1
  have hp := ((hq.2.1 _).mpr rfl).1.1
  have hu := (hc.1.matched_iff _).mpr (.inr hp)
  have h0 (v : Jet) (hv : CellForm none v) (ho : Orth univ (dy c.Q) v.1) :
      0 ≤ ∫ p in Ends.H, cost a (c.U c.Q) v p := by
    have hm := h v hv (ho.mono (fun _ hz _ => hz trivial))
    rw [integral_cost ((hv.int_density hu).mono_set (subset_univ _))
      (hv.int_mass.mono_set (subset_univ _))]
    exact sub_nonneg.mpr hm
  have hs (p : Pt) : c.U c.Q (R 0 p) = c.U c.Q p := by
    simp only [Cells.U,R,zero_sub,Pi.sub_apply,liftLine,hq.2.2.1 _ _]
  have hd (p : Pt) : dy c.Q p = -1 * dy c.Q (R 0 p) := by
    simp only [R,zero_sub,hq.2.2.1.odd (hp.1.1.differentiable (by decide)),neg_one_mul,neg_neg]
  apply by_cost hu
  intro v hv ho
  rw [plane_int (cost_int hv hu)]
  simp_rw [cost_reverse hs v]
  exact add_nonneg (h0 _ hv ho) (h0 _ (reverse hv _) (back_orth ho hd))

theorem original (hc : c.Planar) :
    ∃ a : ℝ, 0 < a ∧ Whole a (liftLine c.lower) (liftLine c.φ) ∧
      ∀ {W}, Matched (c.U W) → W ≠ 0 → W ≠ liftLine c.w₀ → Whole a (c.U W) (dy W) := by
  obtain ⟨a,ha,hl,hw,hq⟩ := SmallGap.halves hc
  refine ⟨a,ha,period (b:=1) (half_pos hc.1.LStar_pos) hc.1.2.1.lift rfl rfl
    (fun _ => rfl) (fun _ => (one_mul _).symm) hl,?_⟩
  intro W hu hn hh
  rcases matched_cases hc hu with he|he|⟨z,rfl⟩|⟨L,hL,z,rfl⟩
  · exact (hn he).elim
  · exact (hh he).elim
  · have hp := ((hc.2.2.2.1.2.1 _).mpr rfl).1.1
    rw [dy_shift (hp.1.1.differentiable (by decide))]
    exact whole_shift (pulse hc hq) z
  · have ht : Wave c.upper (c.W L) (2*(L/2)) := by
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact (hc.2.2.2.2.1.1 L hL).1
    rw [dy_shift (ht.1.1.1.differentiable (by decide))]
    exact whole_shift (periodic hc ht (hw ht)) z

end Tangential.WholeGap

