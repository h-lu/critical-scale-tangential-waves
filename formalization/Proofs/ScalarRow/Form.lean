module
public import Proofs.ScalarRow.Count

/-! The shifted bilinear residual on symmetric pairs and its scalar integral formula. -/
@[expose] public noncomputable section
namespace Tangential.ScalarRow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ModeTurns PairSpace PairMode TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h a η t : ℝ} {R u f : Field} {ξ : Line}
  {S : Wall.System g h u} {d : Family g h u R} {b : Setup g h R}
  {w : Double} {v : Jet} {x y : space b} {n : ℕ} {p q : Line}


def gap (b : Setup g h R) (S : Wall.System g h u) (a : ℝ) (x y : space b) :=
  PairSpace.energy b S 0 x y - (a+S.offset)*⟪injection b 0 x,injection b 0 y⟫

lemma gap_symm (S : Wall.System g h u) (a : ℝ) (x y : space b) :
    gap b S a x y = gap b S a y x :=
  congrArg₂ (fun l r => l - (a+S.offset) * r) (symmetry S 0 x y)
    (real_inner_comm (injection b 0 y) (injection b 0 x))

lemma gap_eq (S : Wall.System g h u) (a : ℝ) (hx : Symmetric x) (hy : Symmetric y) :
    gap b S a x y =
      S.B (front b x) (front b y) - (a+S.offset) * ⟪first b x,first b y⟫ := by
  have hf (l : ℝ) : ReflectLevel.left 0*l + ReflectLevel.right 0*l = l := by
    unfold ReflectLevel.left ReflectLevel.right
    ring
  have hm : ⟪injection b 0 x,injection b 0 y⟫ = ⟪first b x,first b y⟫ := by
    apply (dot zero_mem x y).trans
    have h₁ : second b x = first b x := congrArg (J g.Ω) hx.symm
    have h₂ : second b y = first b y := congrArg (J g.Ω) hy.symm
    exact (congrArg (fun l => ReflectLevel.left 0 * ⟪first b x,first b y⟫ +
      ReflectLevel.right 0 * l) (congrArg₂ (fun u v : H g.Ω => ⟪u,v⟫) h₁ h₂)).trans (hf _)
  have he : PairSpace.energy b S 0 x y = S.B (front b x) (front b y) := by
    apply (apply_energy S 0 x y).trans
    exact (congrArg (fun l => ReflectLevel.left 0 * S.B (front b x) (front b y) +
      ReflectLevel.right 0 * l) (congrArg₂ (fun u v => S.B u v) hx.symm hy.symm)).trans (hf _)
  exact congrArg₂ (fun l r => l - (a+S.offset) * r) he hm

lemma scalar_formula (S : Wall.System g h u) (a : ℝ) (hp : Represents x p) (hq : Represents y q) :
    gap b S a x y = h * ∫ z in TubeWeak.H g, p z *
      LevelPower.op g h (TubeWeak.pot g h u a) R q z := by
  apply (gap_eq S a hp.1 hq.1).trans
  exact (TubeWeak.green S hp.2.2 hq.2.2 ((hq.2.1.test (TubeLap.base b)).physical b) a).trans
    (LevelPower.integral b hp.2.1 hq.2.1 ((S.smooth.mono subset_closure).sub contDiffOn_const))

lemma diagonal (b : Setup g h R) {z : graph g.Ω} (hz : z ∈ LevelPure.space b) :
    ∃ x : space b, Symmetric x ∧ front b x = z := by
  have hp := (LevelPure.iff_mem b (represents z)).mp hz
  obtain ⟨x,hx⟩ := PairSpace.realize b hp
  have hf := hx.first.unique (represents z)
  have hb := hx.second.unique (represents z)
  exact ⟨x,hf.trans hb.symm,hf⟩

lemma lifted (b : Setup g h R) (hq : Scalar g.ell q) :
    ∃ x : space b, Represents x q := by
  have hp := LevelPure.pure b hq
  obtain ⟨z,hz⟩ := encode hp.1
  obtain ⟨x,hx,hf⟩ := diagonal b ((LevelPure.iff_mem b hz).mpr hp)
  exact ⟨x,hx,hq,hf.symm ▸ hz⟩

end Tangential.ScalarRow
