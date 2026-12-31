module
public import Proofs.PairSpace.Form

/-! Polarization identifies the frozen representative kernel with the graph eigen-equation. -/
@[expose] public noncomputable section
namespace Tangential.PairSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}

variable {S : Wall.System g h u}

lemma diff {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (J : E →L[ℝ] F) (c : ℝ) (x y : E) (hs : B y x = B x y) :
    B (y+x) (y+x) - c * ‖J (y+x)‖^2 =
      B y y - c*‖J y‖^2 + (B x x - c*‖J x‖^2) ↔ B x y = c * ⟪J x,J y⟫ := by
  simp only [map_add,add_apply,hs,norm_add_sq_real,real_inner_comm (J x) (J y)]
  constructor <;> intro h <;> linarith only [h]

abbrev Eigen (b : Setup g h R) (S : Wall.System g h u) (η a : ℝ) (x : space b) :=
  RayMin.Eigen (E:=space b) (F:=Target g) (energy b S η) (injection b η) x (a+S.offset)

lemma Represents.subtract (hx : Represents x w) (S : Wall.System g h u)
    (hη : η ∈ Icc (0:ℝ) 1) (a : ℝ) :
    g.reflectedForm h u η w - a * g.reflectedMass η w =
      energy b S η x x - (a + S.offset) * ‖injection b η x‖^2 := by
  rw [hx.energy_eq S η,hx.mass hη]
  ring

lemma replace_iff {a b c d e f : ℝ} {p : Prop} (h : a = d)
    (i : b = e) (j : c = f) (r : d = e + f ↔ p) : a = b + c ↔ p := by
  rw [h,i,j,r]

lemma Represents.polar (hx : Represents x w) (hy : Represents y v)
    (S : Wall.System g h u) (hη : η ∈ Icc (0:ℝ) 1) (a : ℝ) :
    g.reflectedForm h u η (v+w) - a * g.reflectedMass η (v+w) =
      g.reflectedForm h u η v - a * g.reflectedMass η v +
      (g.reflectedForm h u η w - a * g.reflectedMass η w) ↔
    energy b S η x y = (a+S.offset) * ⟪injection b η x,injection b η y⟫ := by
  exact replace_iff ((hy.add hx).subtract S hη a) (hy.subtract S hη a) (hx.subtract S hη a)
    (diff (E:=space b) (F:=Target g) (energy b S η) (injection b η) (a+S.offset)
      x y (symmetry S η y x))

lemma Represents.mode (hx : Represents x w) (S : Wall.System g h u)
    (hη : η ∈ Icc (0:ℝ) 1) :
    g.reflectedMode h u R η a w ↔ 0 < ‖injection b η x‖^2 ∧ Eigen b S η a x := by
  rw [hx.mass hη]
  constructor
  · rintro ⟨_,hp,he⟩
    exact ⟨hp,fun y => (hx.polar (chosen y) S hη a).mp (he _ (chosen y).domain)⟩
  · rintro ⟨hp,he⟩
    refine ⟨hx.domain,hp,fun v hv => ?_⟩
    obtain ⟨y,hy⟩ := realize b hv
    exact (hx.polar hy S hη a).mpr (he y)

end Tangential.PairSpace
