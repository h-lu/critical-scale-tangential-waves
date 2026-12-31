module
public import Proofs.WholeGap.Isometry

/-! Pass from reflected half-periods to a countable partition of the covering plane. -/
@[expose] public noncomputable section
namespace Tangential.WholeGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open HalfGap Ends EvenGap

variable {v : Jet} {f X U : Field} {a l b : ℝ}

def Whole (a : ℝ) (U X : Field) := ∀ v, CellForm none v → Orth univ X v.1 →
  a * cellMass none v ≤ cellQ none U v

lemma by_cost (hu : Matched U) (h : ∀ v, CellForm none v → Orth univ X v.1 →
    0 ≤ ∫ p, cost a U v p) : Whole a U X := by
  intro v hv ho
  have hh := integral_cost (a:=a) (hv.int_density hu) hv.int_mass
  change (∫ p in univ, cost a U v p) = cellQ none U v - a * cellMass none v at hh
  rw [Measure.restrict_univ] at hh
  exact sub_nonneg.mp (hh ▸ h v hv ho)

lemma whole_shift (h : Whole a U X) (z : ℝ) : Whole a (shift U z) (shift X z) := by
  intro v hv ho
  have hi := shift_orth ho (-z)
  rw [← shift_add,neg_add_cancel,shift_zero] at hi
  have ht := h _ (translate hv _) hi
  have hm : cellMass none (shiftJet v (-z)) = cellMass none v := by
    simp only [cellMass,sqMass,region,Measure.restrict_univ]
    exact (move_preserving (-z)).integral_comp (move_embedding _) (fun p => v.1 p ^ 2)
  have he : cellQ none U (shiftJet v (-z)) = cellQ none (shift U z) v := by
    rw [q_eq,q_eq]
    simp only [region,Measure.restrict_univ]
    rw [← (move_preserving (-z)).integral_comp (move_embedding _) (density (shift U z) v)]
    simp only [density,shiftJet,shift,move,neg_add_cancel_right]
  rwa [hm,he] at ht

lemma partition (hl : 0 < l) (hf : Integrable f)
    (hh : ∀ k : ℤ, 0 ≤ ∫ p in slab l, shift f (k • l) p) : 0 ≤ ∫ p, f p := by
  let S := fun k : ℤ => belt (k • l) (l + k • l)
  have he (p : Pt) (k : ℤ) : p ∈ S k ↔ p.2 - k • l ∈ Ioc 0 (0 + l) := by
    simp only [S,belt,mem_ofPred_eq,mem_Ioc,zero_add,sub_pos,sub_le_iff_le_add]
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((existsUnique_sub_zsmul_mem_Ioc hl p.2 0).unique ((he p i).mp hp) ((he p j).mp hq))
  have hu : ⋃ k, S k = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc hl p.2 0
    exact mem_iUnion.mpr ⟨k,(he p k).mpr hk⟩
  have ht := integral_iUnion (fun k => belt_meas (k • l) (l + k • l)) hd (hf.integrableOn)
  change (∫ p in ⋃ k, S k, f p) = ∑' k, ∫ p in S k, f p at ht
  rw [hu,Measure.restrict_univ] at ht
  rw [ht]
  apply tsum_nonneg
  intro k
  unfold S
  rw [← belt_integral _ _ _ (k • l),sub_self,add_sub_cancel_right,belt_open]
  exact hh k

lemma period (hl : 0 < l) (hu : Matched U) (hp : Period U (2*l))
    (hx : Period X (2*l)) (he : ∀ p, U (R (2*l) p) = U p)
    (ho : ∀ p, X p = b * X (R (2*l) p)) (hh : SmallGap.Half l X U a) :
    Whole a U X := by
  have h0 (v : Jet) (hv : CellForm none v) (hz : Orth univ X v.1) :
      0 ≤ ∫ p in slab l, cost a U v p := by
    have hi := restrict_test isOpen_univ (slab_o l) (subset_univ _) ⟨hv.1,hv.2.1⟩
    have hm := hh v hi (hz.mono (fun _ hz' _ => hz' trivial))
    rw [integral_cost ((hv.int_density hu).mono_set (subset_univ _))
      (hv.int_mass.mono_set (subset_univ _))]
    exact sub_nonneg.mpr hm
  apply by_cost hu
  intro v hv hz
  apply partition (mul_pos two_pos hl) (cost_int hv hu)
  intro k
  let w := shiftJet v (k • (2*l))
  have hw := translate hv (k • (2*l))
  have hz' := shift_orth hz (k • (2*l))
  rw [show shift X _ = X from hx.smul_int k] at hz'
  have ht : shift (cost a U v) (k • (2*l)) = cost a U w := by
    change cost a (shift U (k • (2*l))) w = _
    rw [show shift U _ = U from hp.smul_int k]
  rw [ht,slab_integral (f:=cost a U w) (cost_int hw hu).integrableOn]
  simp_rw [cost_reverse (a:=a) he w]
  rw [integral_add (cost_int hw hu).integrableOn (cost_int (reverse hw _) hu).integrableOn]
  exact add_nonneg (h0 _ hw hz') (h0 _ (reverse hw _) (back_orth hz' ho))

end Tangential.WholeGap

