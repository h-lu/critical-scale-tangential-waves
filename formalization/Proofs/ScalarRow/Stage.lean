module
public import Proofs.ScalarRow.Lift

/-! The full ordered row below the scalar endpoint with all multiplicities retained. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a k η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}


abbrev last (d : Family g h u R) (n : ℕ) :=
  path g h u R n 0 + d.S.offset

structure Stage (d : Family g h u R) (n : ℕ) where
  X : Fin (n+1) → space d.tube
  l : Fin (n+1) → ℝ
  Q : Fin (n+1) → Line
  row : PairMode.Ordered d 0 X l
  scalar : ∀ i, Represents (X i) (Q i)

lemma stage (d : Family g h u R) (k : Ready g c ξ h u R n) : Nonempty (Stage d n) := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨X,l,e⟩ := exists_row d ⟨le_rfl,zero_lt_one⟩ n
  have hs (i) : ∃ q, Represents (X i) q := by
    have he : g.reflectedMode h u R 0 (l i-d.S.offset) (PairSpace.pair (X i)) := by
      apply ((chosen (X i)).mode d.S h0).mpr
      have h₁ : ‖injection d.tube 0 (X i)‖^2 = 1 := by
        simpa [real_inner_self_eq_norm_sq] using e.pair i i
      refine ⟨h₁.symm ▸ zero_lt_one,fun y => ?_⟩
      exact (e.eigen i y).trans (congrArg
        (· * ⟪injection d.tube 0 (X i),injection d.tube 0 y⟫) (sub_add_cancel _ _).symm)
    exact to_scalar d.S k (sub_le_iff_le_add.mpr ((e.top i).trans_eq
      (PairMode.level h0 e).symm)) he
  choose Q hQ using hs
  exact ⟨X,l,Q,e,hQ⟩

namespace Stage
variable (e : Stage d n)

lemma top : last d n = e.l 0 := PairMode.level ⟨le_rfl,zero_le_one⟩ e.row

abbrev root := e.Q 0
abbrev peak := e.X 0

lemma unit : ‖injection d.tube 0 e.peak‖^2 = 1 := by
  simpa [real_inner_self_eq_norm_sq,peak] using e.row.pair 0 0

lemma eigen : PairSpace.Eigen d.tube d.S 0 (path g h u R n 0) e.peak := by
  intro y
  exact (e.row.eigen 0 y).trans
    (congrArg (· * ⟪injection d.tube 0 e.peak,injection d.tube 0 y⟫) e.top.symm)

end Stage

end Tangential.ScalarRow
