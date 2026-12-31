module
public import Proofs.ModeTurns.Physical

/-! The two physical Cauchy coordinates exclude three independent modes at a marked level. -/
@[expose] public noncomputable section
namespace Tangential.ModeTurns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation Turns
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R r u f v : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {x y : space b} {n : ℕ}


lemma cancel_pair (P : Fin 3 → Pt) : ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ ∑ i, z i • P i = 0 := by
  obtain ⟨z,hz,h⟩ := excess_coordinates 3 (by decide : Fintype.card (Fin 2) < 3)
    (fun i j => if j = 0 then (P i).1 else (P i).2)
  refine ⟨z,hz,Prod.ext ?_ ?_⟩
  · simpa only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero,smul_eq_mul,ite_true] using h 0
  · simpa [Prod.snd_sum] using h 1

lemma data_sum (b : Setup g h R) {F : Fin n → Field} (hf : ∀ i, Regular g (F i))
    (z : Fin n → ℝ) (η t : ℝ) :
    g.pData h R (∑ i, z i • F i) η t = ∑ i, z i • g.pData h R (F i) η t := by
  suffices hA : ∀ s : Finset (Fin n), Regular g (∑ i ∈ s, z i • F i) ∧
      g.pData h R (∑ i ∈ s, z i • F i) η t = ∑ i ∈ s, z i • g.pData h R (F i) η t from
    (hA Finset.univ).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Regular g 0 := ⟨contDiffOn_const,MemLp.zero⟩
    simp only [Finset.sum_empty]
    exact ⟨h0,by simpa only [zero_smul,add_zero] using data_linear b h0 h0 0 0 η t⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨((hf i).smul _).add ih.1,?_⟩
    simpa only [one_smul,ih.2] using data_linear b (hf i) ih.1 (z i) 1 η t

theorem multiplicity (b : Setup g h R) (S : Wall.System g h u) (hu : g.Solution h u)
    (hξ : GaussianCutoff ξ) (hm : Marking g c ξ h u R 1 a) :
    ¬ Directions ℝ (g.Mode h u a) 3 := by
  intro hd
  obtain ⟨F,hF,hc⟩ := basis_test hd
  obtain ⟨z,hz,he⟩ := cancel_pair (fun i => g.pData h R (F i) 1 0)
  obtain ⟨x,hx,hp⟩ := physical_read b S hu (hc z hz)
  apply (hx.mark hξ ⟨zero_le_one,le_rfl⟩ hm hp 0).2.1
  exact (data_sum b (fun i => physical_regular b S hu (hF i)) z 1 0).trans he

end Tangential.ModeTurns
