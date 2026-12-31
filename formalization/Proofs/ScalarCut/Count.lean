module
public import Proofs.ScalarCut.Contradiction

/-! The nodal upper bound, parity, and the exact count for the indexed physical level. -/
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


lemma upper (e : Stage d n) (k : Ready g c ξ h u R n) : e.num ≤ n+1 := by
  by_contra! hn
  obtain ⟨P⟩ := select (e.count k).1 hn
  have hq : Scalar g.ell e.root := (e.scalar 0).2.1
  choose X hX using fun i => (P.arc i).exists_trial d.tube hq
  have hz (i j) : gap d.tube d.S (path g h u R n 0) (X i) (X j) = 0 := by
    by_cases he : i = j
    · subst j
      exact (hX i).null e
    exact (hX i).separate d.S _ (hX j) (P.disjoint i j he)
  obtain ⟨w,hw,ho⟩ := RayMin.cancel (E:=space d.tube) (F:=Target g)
    (injection d.tube 0) (fun i : Fin n => e.X i.succ) (Nat.lt_succ_self n) X
  have he := e.lower_eigen ho (zero_sum d.S hz w).le
  exact impossible P (e.loop k) hw hq.smooth.continuous (k.marking _ zero_mem)
    he (trace_sum hq hX w)

theorem count (e : Stage d n) (k : Ready g c ξ h u R n) : e.num = 2*((n+1)/2) := by
  have h₁ := ScalarIndex.lower e k
  have h₂ := upper e k
  obtain ⟨m,hm⟩ := (e.count k).2
  omega

theorem correct (d : Family g h u R) (k : Ready g c ξ h u R n) :
    Correct g c ξ h u (n+1) := by
  obtain ⟨e⟩ := stage d k
  exact e.correct k (count e k)

end Tangential.ScalarCut
