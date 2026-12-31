module
public import Proofs.ScalarCut.Local

/-! Each nodal restriction has zero residual and disjoint restrictions have zero mixed residual. -/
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


variable {i j : Arc g.ell q}

lemma Arc.off (b : Setup g h R) (i : Arc g.ell q) (z) (hz : z ∉ i.area b) :
    (i.cut b).1 z = 0 ∧ (i.cut b).2.1 z = 0 ∧ (i.cut b).2.2 z = 0 :=
  ⟨indicator_of_notMem hz _,indicator_of_notMem hz _,indicator_of_notMem hz _⟩

lemma Arc.separate (b : Setup g h R) (hd : Disjoint i.segment j.segment) :
    Disjoint (i.area b) (j.area b) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨p,hp,rfl⟩,_⟩ ⟨hj,_⟩
  have hm : p ∈ panel g h := ⟨⟨i.lo.trans hp.1.1.le,hp.1.2.trans i.hi⟩,hp.2⟩
  exact disjoint_left.mp hd hp.1 ((on_panel b.toTube j.lo j.hi.le hm).mp hj)

lemma Trial.localize (S : Wall.System g h u) (a : ℝ) (hx : Trial b i x)
    (hy : ScalarRow.Represents y q) : gap b S a x x = gap b S a x y := by
  exact (read_gap S a hx.sym hx.sym hx.rep hx.rep).trans
    ((cross_eq g h u a (i.off b) (f:=LevelPure.lift g h R q)
      (fun _ hz => ⟨indicator_of_mem hz _,indicator_of_mem hz _,indicator_of_mem hz _⟩)).trans
      (read_gap S a hx.sym hy.1 hx.rep hy.2.2).symm)

lemma Trial.separate (S : Wall.System g h u) (a : ℝ) (hx : Trial b i x)
    (hy : Trial b j y) (hd : Disjoint i.segment j.segment) : gap b S a x y = 0 := by
  apply (read_gap S a hx.sym hy.sym hx.rep hy.rep).trans
  have hv (z) (hz : z ∈ i.area b) : (j.cut b).1 z = (0 : Field) z ∧
      (j.cut b).2.1 z = dx 0 z ∧ (j.cut b).2.2 z = dy 0 z := by
    simpa only [dx_zero,dy_zero,Pi.zero_apply] using
      j.off b z (disjoint_left.mp (Arc.separate b hd) hz)
  exact (cross_eq g h u a (i.off b) hv).trans (by simp [cross,jet])

lemma Trial.null (e : Stage d n) {i : Arc g.ell e.root} {y : space d.tube}
    (hy : Trial d.tube i y) : gap d.tube d.S (path g h u R n 0) y y = 0 :=
  (hy.localize d.S _ (e.scalar 0)).trans ((gap_symm d.S _ y e.peak).trans (e.vanish y))

end Tangential.ScalarCut
