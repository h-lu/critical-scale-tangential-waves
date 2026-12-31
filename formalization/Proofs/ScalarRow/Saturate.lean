module
public import Proofs.ScalarRow.Form

/-! Saturation criteria for the original reflected eigenvalue at the scalar endpoint. -/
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


namespace Stage
abbrev remaining := RayMin.rest (E:=space d.tube) (F:=Target g)
  (injection d.tube 0) (fun i : Fin n => e.X i.succ)

lemma diag (z : space d.tube) :
    gap d.tube d.S (path g h u R n 0) z z =
      PairSpace.energy d.tube d.S 0 z z - e.l 0 * ‖injection d.tube 0 z‖^2 :=
  congrArg₂ (fun l r => PairSpace.energy d.tube d.S 0 z z - l*r)
    e.top (real_inner_self_eq_norm_sq _)

lemma lower_eigen (hz : z ∈ e.remaining)
    (he : gap d.tube d.S (path g h u R n 0) z z ≤ 0) :
    PairSpace.Eigen d.tube d.S 0 (path g h u R n 0) z := by
  have hh := sub_nonpos.mp ((e.diag z).symm.le.trans he)
  have ht := e.row.at_lower (symmetry _ _) hz hh
  exact fun y => (ht y).trans
    (congrArg (· * ⟪injection d.tube 0 z,injection d.tube 0 y⟫) e.top.symm)

lemma upper_eigen {w : Fin (n+1) → ℝ}
    (he : 0 ≤ gap d.tube d.S (path g h u R n 0) (RayMin.part e.X w) (RayMin.part e.X w)) :
    PairSpace.Eigen d.tube d.S 0 (path g h u R n 0) (RayMin.part e.X w) := by
  have hh := sub_nonneg.mp (he.trans_eq (e.diag _))
  have ht := e.row.at_upper hh
  exact fun y => (ht y).trans (congrArg
    (· * ⟪injection d.tube 0 (RayMin.part e.X w),injection d.tube 0 y⟫) e.top.symm)

lemma vanish (z : space d.tube) : gap d.tube d.S (path g h u R n 0) e.peak z = 0 :=
  sub_eq_zero.mpr (e.eigen z)

end Stage

end Tangential.ScalarRow
