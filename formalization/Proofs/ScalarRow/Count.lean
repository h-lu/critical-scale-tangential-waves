module
public import Proofs.ScalarRow.Stage

/-! Counting zeros of the last scalar mode and of every other mode at its eigenvalue. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}

variable {z : space d.tube} (e : Stage d n) (k : Ready g c ξ h u R n)


lemma zero_mem : (0:ℝ) ∈ ModeTurns.interval := ⟨le_rfl,zero_le_one⟩

lemma Represents.read (hp : Represents x p) (he : PairSpace.Eigen b S 0 a x) :
    Reads b S 0 a x (LevelPure.lift g h R p) :=
  ⟨lift_regular b hp.2.1,hp.2.2.val,he⟩

namespace Stage

def num := Turns.turns g.ell (Turns.data h e.root)

lemma positive : 0 < ‖injection d.tube 0 e.peak‖^2 := zero_lt_one.trans_eq e.unit.symm

lemma read : Reads d.tube d.S 0 (path g h u R n 0) e.peak (LevelPure.lift g h R e.root) :=
  (e.scalar 0).read e.eigen

include k

lemma loop : Turns.Loop g.ell (Turns.data h e.root) := by
  rw [← data d.tube (e.scalar 0).2.1]
  exact TraceTurn.loop d.tube e.read.regular.smooth
    (e.read.mark k.cutoff zero_mem (k.marking _ zero_mem) e.positive)

lemma count : Exactly (Turns.zeros g.ell e.root) e.num ∧ Even e.num :=
  Turns.count d.tube.geo.length d.tube.pos ((e.scalar 0).2.1.smooth.differentiable (by simp))
    (e.loop k)

lemma shared (hp : Represents z p) (he : PairSpace.Eigen d.tube d.S 0 (path g h u R n 0) z)
    (hz : 0 < ‖injection d.tube 0 z‖^2) : Exactly (Turns.zeros g.ell p) e.num := by
  have hm := k.marking _ zero_mem
  have hl := TraceTurn.loop d.tube (hp.read he).regular.smooth
    ((hp.read he).mark k.cutoff zero_mem hm hz)
  have hc := ModeTurns.common (hp.read he) e.read k.cutoff zero_mem hm hz e.positive
  unfold ModeTurns.count at hc
  rw [data d.tube hp.2.1] at hl hc
  rw [data d.tube (e.scalar 0).2.1] at hc
  rw [num,← hc]
  exact (Turns.count d.tube.geo.length d.tube.pos
    (hp.2.1.smooth.differentiable (by simp)) hl).1

lemma correct (he : e.num = 2*((n+1)/2)) :
    Correct g c ξ h u (n+1) := by
  obtain ⟨s,_⟩ := choose_mode d k.solution zero_mem n
  apply ModeTurns.criterion d k.solution k.cutoff k.marking s
  have hh := ModeTurns.common (s.reads zero_mem) e.read k.cutoff zero_mem (k.marking _ zero_mem)
    (s.positive zero_mem) e.positive
  unfold ModeTurns.count at hh
  rw [data d.tube (e.scalar 0).2.1] at hh
  exact hh.trans he

end Stage

end Tangential.ScalarRow
