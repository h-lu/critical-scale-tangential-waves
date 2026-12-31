module
public import Proofs.PairSpace.Represent

/-! A compact mass map with the two nonnegative weights, including the degenerate endpoint. -/
@[expose] public noncomputable section
namespace Tangential.PairSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation TubeMeasure Reflection ReflectLevel Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R u : Field} {v w : Double}
  {b : Setup g h R} {n : ℕ}

variable {x y : space b}


abbrev Target (g : Geometry) := WithLp 2 (H g.Ω × H g.Ω)

def first (b : Setup g h R) := (J g.Ω).comp (front b)
def second (b : Setup g h R) := (J g.Ω).comp (back b)

def injection (b : Setup g h R) (η : ℝ) : space b →L[ℝ] Target g :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((√(ReflectLevel.left η) • first b).prod (√(ReflectLevel.right η) • second b))

lemma compact (b : Setup g h R) (S : Wall.System g h u) (η : ℝ) :
    IsCompactOperator (injection b η) := by
  let iso := (WithLp.prodContinuousLinearEquiv 2 ℝ (H g.Ω) (H g.Ω)).symm.toContinuousLinearMap
  let L := iso.comp (ContinuousLinearMap.inl ℝ _ _)
  let K := iso.comp (ContinuousLinearMap.inr ℝ _ _)
  have hl := ((S.dom.compact_mass.comp_clm (front b)).smul (√(ReflectLevel.left η))).clm_comp L
  have hk := ((S.dom.compact_mass.comp_clm (back b)).smul (√(ReflectLevel.right η))).clm_comp K
  have he : ⇑(injection b η) =
      (fun x => L (√(ReflectLevel.left η) • first b x)) + (fun x => K (√(ReflectLevel.right η) • second b x)) := by
    ext1 x
    change iso (√(ReflectLevel.left η) • first b x,√(ReflectLevel.right η) • second b x) =
      iso (√(ReflectLevel.left η) • first b x,0) + iso (0,√(ReflectLevel.right η) • second b x)
    rw [← map_add]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
  rw [he]
  exact hl.add hk

lemma dot (hη : η ∈ Icc (0:ℝ) 1) (x y : space b) :
    ⟪injection b η x,injection b η y⟫ =
      ReflectLevel.left η * ⟪first b x,first b y⟫ + ReflectLevel.right η * ⟪second b x,second b y⟫ := by
  rw [WithLp.prod_inner_apply]
  change ⟪√(ReflectLevel.left η) • first b x,√(ReflectLevel.left η) • first b y⟫ +
    ⟪√(ReflectLevel.right η) • second b x,√(ReflectLevel.right η) • second b y⟫ = _
  simp only [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    sq_sqrt (weights hη).1.le,sq_sqrt (weights hη).2]

lemma square (hη : η ∈ Icc (0:ℝ) 1) (x : space b) :
    ‖injection b η x‖^2 =
      ReflectLevel.left η * ‖first b x‖^2 + ReflectLevel.right η * ‖second b x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using dot hη x x

lemma Represents.mass (hx : Represents x w) (hη : η ∈ Icc (0:ℝ) 1) :
    ‖injection b η x‖^2 = g.reflectedMass η w := by
  rw [square hη]
  exact congrArg₂ (mean η) hx.first.mass hx.second.mass

end Tangential.PairSpace
