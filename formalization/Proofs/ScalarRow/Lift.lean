module
public import Proofs.ScalarRow.Symmetric
public import Proofs.RayMin.Equality

/-! Symmetric lifts, their projected data, and linearity on finite combinations. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a k η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}


lemma lift_regular (b : Setup g h R) (hq : Scalar g.ell q) :
    MomentSize.Regular g (LevelPure.lift g h R q) :=
  MomentSize.Regular.closed b.geo ((hq.test (TubeLap.base b)).physical b).1.contDiffOn

lemma data (b : Setup g h R) (hq : Scalar g.ell q) :
    g.pData h R (LevelPure.lift g h R q) 0 = Turns.data h q := by
  funext t
  simp only [Geometry.pData,project b hq,mul_zero,zero_mul,sub_zero,Turns.data]

lemma Symmetric.linear (hx : Symmetric x) (hy : Symmetric y) (l k : ℝ) :
    Symmetric (l • x + k • y) := by
  unfold Symmetric at *
  simp only [map_add,map_smul,hx,hy]

set_option maxHeartbeats 400000 in
lemma Represents.linear (hp : Represents x p) (hq : Represents y q) (l k : ℝ) :
    Represents (l • x + k • y) (l • p + k • q) := by
  have hsym := hp.1.linear hq.1 l k
  have hr := ((lift_regular b hp.2.1).smul l).add ((lift_regular b hq.2.1).smul k)
  have hv := of_read hsym hr (by
    simp only [map_smul,map_add]
    exact (Lp.coeFn_add ..).trans (((Lp.coeFn_smul l _).trans (hp.2.2.val.const_smul l)).add
      ((Lp.coeFn_smul k _).trans (hq.2.2.val.const_smul k))))
  rwa [ModeTurns.project_linear b (TubeLap.base b) (lift_regular b hp.2.1)
    (lift_regular b hq.2.1),project b hp.2.1,project b hq.2.1] at hv

lemma combination {X : Fin (n+1) → space b} {Q : Fin (n+1) → Line}
    (hr : ∀ i, Represents (X i) (Q i)) (z : Fin (n+1) → ℝ) :
    Represents (RayMin.part X z) (∑ i, z i • Q i) := by
  suffices hh : ∀ s : Finset (Fin (n+1)), Represents (∑ i ∈ s, z i • X i) (∑ i ∈ s, z i • Q i)
    from hh Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,zero_smul,add_zero] using (hr 0).linear (hr 0) 0 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa only [one_smul] using (hr i).linear ih (z i) 1

end Tangential.ScalarRow
