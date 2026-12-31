module
public import Proofs.LevelInverse.Shift

/-! Resolvent of the shifted symmetric form with physical mass as the data space. -/
@[expose] public noncomputable section
namespace Tangential.LevelInverse
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d t : ℝ} {R u f : Field} {v : Jet} {x y : graph g.Ω}
  {n N : ℕ}

lemma solve_closed {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (L : E →L[ℝ] F) (D : Submodule ℝ E) [CompleteSpace D]
    (hb : IsCoercive B) (d : ℝ) :
    ∃ T : E →L[ℝ] E, ∀ x : E, T x ∈ D ∧ ∀ z ∈ D, B (T x) z = d * ⟪L x,L z⟫ := by
  let A : D →L[ℝ] D →L[ℝ] ℝ := ((B.comp D.subtypeL).flip.comp D.subtypeL).flip
  have ha : IsCoercive A := by
    obtain ⟨k,hk,hu⟩ := hb
    exact ⟨k,hk,fun v => hu v.val⟩
  let J := L.comp D.subtypeL
  let t := (ha.formSolutionMap J).comp (d • L)
  refine ⟨D.subtypeL.comp t,fun x => ⟨(t x).property,fun z hz => ?_⟩⟩
  have he := ha.apply_formSolutionMap J (d • L x) ⟨z,hz⟩
  rw [real_inner_smul_left] at he
  exact he

structure Inverse (b : Setup g h R) (S : Wall.System g h u) (k d : ℝ) where
  map : graph g.Ω →L[ℝ] graph g.Ω
  solves : ∀ x, Stationary b S k d (map x) x
  pos : 0 < d

variable {b : Setup g h R} {S : Wall.System g h u}

lemma inverse (b : Setup g h R) (S : Wall.System g h u) (hb : Floor g h u k)
    (hk : 0 < k) (hd : 0 < d) : Nonempty (Inverse b S k d) := by
  obtain ⟨T,hT⟩ := solve_closed (E:=graph g.Ω) (F:=H g.Ω) (B:=shifted S k)
    (J g.Ω) (space b) (coercive S hb hk) d
  refine ⟨⟨T,fun x => ⟨(hT x).1,fun z hz => ?_⟩,hd⟩⟩
  rw [← apply]
  exact (hT x).2 z hz

namespace Inverse
variable (r : Inverse b S k d)

lemma test (x : graph g.Ω) (hy : y ∈ space b) :
    shifted S k (r.map x) y = d * ⟪J g.Ω x,J g.Ω y⟫ := (r.solves x).2 y hy

lemma energy (x : graph g.Ω) :
    shifted S k (r.map x) (r.map x) ≤ d * (‖J g.Ω x‖ * ‖J g.Ω (r.map x)‖) := by
  rw [r.test x (r.solves x).1]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm ..)) r.pos.le

lemma symm (x y : graph g.Ω) :
    ⟪J g.Ω (r.map x),J g.Ω y⟫ = ⟪J g.Ω x,J g.Ω (r.map y)⟫ := by
  apply mul_left_cancel₀ r.pos.ne'
  rw [real_inner_comm (J g.Ω y) (J g.Ω (r.map x)),← r.test _ (r.solves x).1,
    ← r.test _ (r.solves y).1,symmetric]

lemma smooth (hx : Rep x (jet f)) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    ∃ q, TubeMoment.Scalar g.ell q ∧ Rep (r.map x) (jet (LevelPure.lift g h R q)) :=
  stationary b S (r.solves x) hx hf

end Inverse

end Tangential.LevelInverse
