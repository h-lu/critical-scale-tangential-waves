module
public import Proofs.Repeat.Nodal

/-! The exact negative count on every integer repeat, at every
choice of origin on the cylinder. -/
public noncomputable section
namespace Tangential.Repeat
open Nodal
variable {c : Cells} {L T : ℝ} {d n : ℕ} {W U : Field}

theorem lower (hc : c.Lines) (hw : Wave c.upper W L)
    (ht : T = ((d+1:ℕ):ℝ)*(L/2)) (ha : Allowed (some T) W) :
    Directions ℝ (Negative (some T) (c.U W)) d := by
  let v (i : Fin d) := part (arc T (L/2) i) (dy W)
  have hm := hw.1.dy_mode hc.isUpper ha (show FiniteEnds (some T) W from ha.1)
  have hv (i : Fin d) : CellForm (some T) (v i) :=
    (side hc hw ha ht (Nat.lt_succ_of_lt i.isLt)).form (repeated T _ _) hm.form
  refine isotropic ((hc.matched_iff _).mpr (.inr hw.1)) ha hv (fun i j => ?_)
    (nondegenerate hc hw ha ht hv (fun _ => rfl))
  by_cases h : i = j
  · subst j
    rw [energy_self]
    exact part_zero hm (hv i)
  exact Nodal.disjoint (Repeat.disjoint ha.1 (half_pos hw.2.1) ht
    (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_of_lt j.isLt) (fun e => h (Fin.ext e))) _ _ _

lemma translate (hu : Matched U) (hp : Period U T) (a : ℝ)
    (h : Directions ℝ (Negative (some T) U) d) :
    Directions ℝ (Negative (some T) (shift U a)) d := by
  let B : Jet →ₗ[ℝ] Jet :=
    { toFun := fun v => shiftJet v a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => B (v i),fun b hb => ?_⟩
  simp_rw [← map_smul,← map_sum]
  have hh := hv b hb
  have hf := hh.1.rotate a
  have hn := hh.2.2
  rw [zero_mul,← q_rotate hh.1 hu hp a] at hn
  exact ⟨hf,hf.mass_pos_of_neg hn,by rw [zero_mul]; exact hn⟩

lemma repeat_period (hp : Period W L) (ht : T = n*L) : Period W T := by
  subst T
  simpa only [zsmul_eq_mul,Int.cast_natCast] using hp.smul_int n

theorem count (hc : c.Lines) (hw : Wave c.upper W L) (hv : Variational c.upper L W)
    (ht : T = n*L) (hn : 1 ≤ n) (ht' : 0 < T) (a : ℝ) :
    Count ℝ (Negative (some T) (c.U (shift W a))) (2*n-1) := by
  have ha : Allowed (some T) W := ⟨ht',repeat_period hw.2.2.1 ht⟩
  have he : T = ((2*n-1+1:ℕ):ℝ)*(L/2) := by
    rw [show 2*n-1+1 = 2*n by omega,ht]
    push_cast
    ring
  have hu := (hc.matched_iff W).mpr (.inr hw.1)
  have hp := (ha.sub_line c.upper).2
  refine ⟨translate hu hp a (lower hc hw he ha),fun h => ?_⟩
  have hk := translate ((hc.matched_iff _).mpr (.inr (hw.1.shift a))) (hp.shift a) (-a) h
  change Directions ℝ (Negative (some T) (shift (shift (c.U W) a) (-a))) _ at hk
  rw [← shift_add,neg_add_cancel,shift_zero] at hk
  exact upper hc hw hv he ha hk

end Tangential.Repeat
