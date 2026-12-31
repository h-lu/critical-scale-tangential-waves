module
public import Proofs.ScalarIndex.Positive

/-! The index is at most the number of zeros plus one, including the zero-free case. -/
@[expose] public noncomputable section
namespace Tangential.ScalarIndex
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ScalarRow ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {T s z : ℝ} {r : Line}


lemma choose_zeros (Q : Fin (n+1) → Line) (hT : 0 < T) {m : ℕ}
    (hc : Exactly (Turns.zeros T q) m) (hn : m < n) :
    ∃ w : Fin (n+1) → ℝ, w ≠ 0 ∧
      Turns.zeros T q ⊂ Turns.zeros T (∑ i, w i • Q i) := by
  obtain ⟨s,hs,he⟩ := (Ico_infinite hT).exists_notMem_finite hc.1
  let Z := insert s (Turns.zeros T q)
  let : Fintype Z := (hc.1.insert s).fintype
  have hz : Fintype.card Z < n+1 := by
    rw [fintypeCard_eq_ncard]
    unfold Z
    rw [ncard_insert_of_notMem he hc.1,hc.2]
    omega
  obtain ⟨w,hw,hq⟩ := excess_coordinates _ hz (fun i z => Q i z.val)
  have h0 (x : ℝ) (hx : x ∈ Z) : (∑ i, w i • Q i) x = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hq ⟨x,hx⟩
  refine ⟨w,hw,fun x hx => ⟨hx.1,h0 x (mem_insert_of_mem _ hx)⟩,fun h => he ?_⟩
  exact h ⟨hs,h0 s (mem_insert _ _)⟩

theorem lower (e : Stage d n) (k : Ready g c ξ h u R n) : n ≤ e.num := by
  by_contra! hn
  have hc := (e.count k).1
  obtain ⟨w,hw,hz⟩ := choose_zeros e.Q d.tube.geo.length hc hn
  have hp := combination e.scalar w
  have he := e.upper_eigen (nodal e k hp hz.1)
  have ht := e.shared k hp he (e.row.positive hw)
  exact (ncard_lt_ncard hz ht.1).ne (hc.2.trans ht.2.symm)

end Tangential.ScalarIndex
