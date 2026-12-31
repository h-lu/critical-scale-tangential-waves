module
public import Proofs.PairMode.Row

/-! At parameter one every physical eigenvector has an exact representative lift. -/
@[expose] public noncomputable section
namespace Tangential.PairMode
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PairSpace Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

variable {d : Family g h u R} {f : Field}


lemma one_dot (x y : space b) :
    ⟪injection b 1 x,injection b 1 y⟫ = ⟪first b x,first b y⟫ := by
  exact (dot (η:=1) ⟨zero_le_one,le_rfl⟩ x y).trans (by
    norm_num [ReflectLevel.left,ReflectLevel.right])

lemma one_sq (x : space b) : ‖injection b 1 x‖^2 = ‖first b x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using one_dot x x

lemma one_energy (S : Wall.System g h u) (x y : space b) :
    PairSpace.energy b S 1 x y = S.B (front b x) (front b y) :=
  (apply_energy S 1 x y).trans (by norm_num [ReflectLevel.left,ReflectLevel.right])

lemma one_eigen (he : S.Eigen (front b x) a) : PairSpace.Eigen b S 1 a x := by
  intro y
  exact (one_energy S x y).trans ((he (front b y)).trans
    (congrArg ((a+S.offset) * ·) (one_dot x y).symm))

lemma lift_exists (b : Setup g h R) {z : graph g.Ω} (hz : Rep z (jet f))
    (hf : ContDiffOn ℝ 1 f g.Ω) :
    ∃ x : space b, front b x = z ∧ Represents x (ReflectLift.lift g h R (jet f)) := by
  obtain ⟨x,hx⟩ := realize b (ReflectLift.lifted b hz.form hf)
  exact ⟨x,hx.first.unique hz,hx⟩

lemma lift_mode (b : Setup g h R) (S : Wall.System g h u) (hf : g.Mode h u a f) :
    g.reflectedMode h u R 1 a (ReflectLift.lift g h R (jet f)) := by
  obtain ⟨z,hz,he⟩ := S.from_mode hf
  obtain ⟨x,hx,hr⟩ := lift_exists b hz (hf.1.1.mono subset_closure)
  apply (hr.mode S ⟨zero_le_one,le_rfl⟩).mpr
  refine ⟨?_,one_eigen (hx.symm ▸ he)⟩
  exact (show 0 < g.mass (jet f) from hf.2.2.2.1).trans_eq
    ((hr.first.mass.symm).trans (one_sq x).symm)

lemma test (d : Family g h u R) (i : ℕ) :
    ∃ x : space d.tube, front d.tube x = d.r.vec i := by
  obtain ⟨f,hf,hr⟩ := d.r.mode i
  obtain ⟨x,hx,_⟩ := lift_exists d.tube hr (hf.1.1.mono subset_closure)
  exact ⟨x,hx⟩

end Tangential.PairMode
