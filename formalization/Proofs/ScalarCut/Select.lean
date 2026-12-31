module
public import Proofs.ScalarCut.Sum
public import Mathlib.Data.Finset.Sort

/-! Select successive disjoint arcs while leaving a nonempty terminal interval unused. -/
@[expose] public noncomputable section
namespace Tangential.ScalarCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {l r T : ℝ} {z : Pt} {D : Set Pt}


structure Chain (T : ℝ) (q : Line) (n : ℕ) where
  arc : Fin n → Arc T q
  disjoint : ∀ i j, i ≠ j → Disjoint (arc i).segment (arc j).segment
  tail : ℝ
  lo : 0 ≤ tail
  hi : tail < T
  le : ∀ i, (arc i).r ≤ tail

lemma select {m : ℕ} (hc : Exactly (Turns.zeros T q) m) (hn : n < m) :
    Nonempty (Chain T q n) := by
  classical
  let Z := hc.1.toFinset
  have hZ : Z.card = m := (ncard_eq_toFinset_card _ hc.1).symm.trans hc.2
  let e := Z.orderEmbOfFin hZ
  let a := fun i : Fin (n+1) => e (i.castLE hn)
  have ha : StrictMono a := fun _ _ h => e.strictMono h
  have he (i : Fin (n+1)) : a i ∈ Turns.zeros T q :=
    hc.1.mem_toFinset.mp (Z.orderEmbOfFin_mem hZ (i.castLE hn))
  let P (i : Fin n) : Arc T q := ⟨a i.castSucc,a i.succ,
    (he _).1.1,(he _).1.2,ha Fin.castSucc_lt_succ,(he _).2,(he _).2⟩
  have hd (i j : Fin n) (h : i < j) : Disjoint (P i).segment (P j).segment := by
    have hl : (P i).r ≤ (P j).l := ha.monotone (show i.succ ≤ j.castSucc from h)
    exact disjoint_left.mpr fun _ hx hy => hx.2.not_ge (hl.trans hy.1.le)
  exact ⟨P,fun i j h => (lt_or_gt_of_ne h).elim (hd i j) (fun ht => (hd j i ht).symm),
    a (Fin.last n),(he _).1.1,(he _).1.2,fun i => ha.monotone (Fin.le_last _)⟩

def sum (P : Chain T q n) (w : Fin n → ℝ) :=
  ∑ i, w i • (P.arc i).segment.indicator q

lemma single (P : Chain T q n) (w : Fin n → ℝ) {i : Fin n} (ht : t ∈ (P.arc i).segment) :
    sum P w t = w i * q t := by
  rw [sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [Pi.smul_apply,indicator_of_mem ht,smul_eq_mul]
  · intro j _ hj
    have hn := disjoint_left.mp (P.disjoint i j hj.symm) ht
    rw [Pi.smul_apply,indicator_of_notMem hn,smul_zero]
  simp

lemma unused (P : Chain T q n) (w : Fin n → ℝ) (ht : P.tail < t) :
    sum P w t = 0 := by
  rw [sum,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hn : t ∉ (P.arc i).segment := fun h => ht.not_ge (h.2.le.trans (P.le i))
  rw [Pi.smul_apply,indicator_of_notMem hn,smul_zero]

end Tangential.ScalarCut
