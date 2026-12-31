module
public import Proofs.CylSpectrum.Finite

/-! Strict min–max counts at every threshold, with the frozen one-based indexing. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System.Resolution
variable {d : System c T M V} (r : d.Resolution) {ι : Type*} {k : ι → ℕ}

lemma no_below [Fintype ι] {n : ℕ} (hk : ∀ i, r.l i < a → ∃ t, k t = i)
    (hn : Fintype.card ι < n) : ¬ Directions ℝ (Below (CellForm (some T)) (CylForm.mass T M) (form T M V) a) n := by
  intro he
  obtain ⟨b,hb,hb'⟩ := basis_test he
  obtain ⟨z,hz,ho⟩ := r.cancel k hn (fun i => (b i).1) (fun i => (hb i).1.l2)
  have hv := hb' z hz
  apply hv.2.2.not_ge
  apply r.lower hv.1
  intro i hi
  obtain ⟨t,rfl⟩ := hk i hi
  rw [fst_jet_sum]
  exact ho t

lemma count_below [Fintype ι] (hk : Function.Injective k) (hl : ∀ i, r.l (k i) < a)
    (hs : ∀ i, r.l i < a → ∃ t, k t = i) :
    Count ℝ (Below (CellForm (some T)) (CylForm.mass T M) (form T M V) a) (Fintype.card ι) :=
  ⟨directions_card (fun i => jet (r.vec (k i))) (fun _ => r.below_sum hk hl),
    r.no_below hs (Nat.lt_succ_self _)⟩

lemma below_iff (n : ℕ) : Directions ℝ (Below (CellForm (some T)) (CylForm.mass T M) (form T M V) a) (n+1) ↔ r.l n < a := by
  constructor
  · intro ht
    by_contra! he
    refine r.no_below (k:=fun i : Fin n => i.val) ?_ (by simp) ht
    intro i hi
    exact ⟨⟨i,lt_of_not_ge (fun h => hi.not_ge (he.trans (r.mono h)))⟩,rfl⟩
  exact fun ht => ⟨fun i => jet (r.vec i.val),fun _ hn =>
    r.below_sum (k:=fun i : Fin (n+1) => i.val) Fin.val_injective
      (fun i => (r.mono (Nat.le_of_lt_succ i.isLt)).trans_lt ht) hn⟩

lemma level (n : ℕ) : Tangential.level (CellForm (some T)) (CylForm.mass T M) (form T M V) (n+1) = r.l n := by
  have he : {a | Directions ℝ (Below (CellForm (some T)) (CylForm.mass T M) (form T M V) a) (n+1)} = Ioi (r.l n) :=
    Set.ext fun _ => r.below_iff n
  rw [Tangential.level,he,csInf_Ioi]

lemma finite_le (a : ℝ) : {i | r.l i ≤ a}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (r.top.eventually (eventually_gt_atTop a))
  exact (finite_Iio N).subset fun i (hi : r.l i ≤ a) =>
    lt_of_not_ge fun h => (hN i h).not_ge hi

lemma exactly (p : ℝ → Prop) (hp : {i | p (r.l i)}.Finite) :
    Exactly {i | 1 ≤ i ∧ p (Tangential.level (CellForm (some T)) (CylForm.mass T M) (form T M V) i)} {i | p (r.l i)}.ncard := by
  have he : {i | 1 ≤ i ∧ p (Tangential.level (CellForm (some T)) (CylForm.mass T M) (form T M V) i)} = Nat.succ '' {i | p (r.l i)} := by
    ext i
    cases i with
    | zero => simp
    | succ i => simp [r.level]
  rw [he]
  exact ⟨hp.image _,ncard_image_of_injective _ Nat.succ_injective⟩

end System.Resolution

end Tangential.CylForm
