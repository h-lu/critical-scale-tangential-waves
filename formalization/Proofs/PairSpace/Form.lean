module
public import Proofs.PairSpace.Mass

/-! The shifted two-component form and coercivity up to the physical endpoint. -/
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


instance normedSpace : NormedSpace ℝ (space b) := innerSpace.toNormedSpace

def energy (b : Setup g h R) (S : Wall.System g h u) (η : ℝ) :
    space b →L[ℝ] space b →L[ℝ] ℝ :=
  ReflectLevel.left η • ((S.B.comp (front b)).flip.comp (front b)).flip +
    ReflectLevel.right η • ((S.B.comp (back b)).flip.comp (back b)).flip

lemma apply_energy (S : Wall.System g h u) (η : ℝ) (x y : space b) :
    energy b S η x y = ReflectLevel.left η * S.B (front b x) (front b y) +
      ReflectLevel.right η * S.B (back b x) (back b y) := rfl

lemma symmetry (S : Wall.System g h u) (η : ℝ) (x y : space b) :
    energy b S η x y = energy b S η y x := by
  exact congrArg₂ (mean η) (S.symm (front b x) (front b y)) (S.symm (back b x) (back b y))

lemma Represents.energy_eq (hx : Represents x w) (S : Wall.System g h u) (η : ℝ) :
    energy b S η x x = g.reflectedForm h u η w + S.offset * g.reflectedMass η w := by
  rw [apply_energy,S.diagonal hx.first,S.diagonal hx.second]
  unfold Geometry.reflectedForm Geometry.reflectedMass mean ReflectLevel.left ReflectLevel.right
  ring

abbrev Lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) := IsCoercive B

lemma lower_real {p q C x y z U V : ℝ} (hq : 0 < q) (hp : q ≤ p)
    (hC : 0 < C) (hf : C*x*x ≤ U) (hb : C*y*y ≤ V) (he : z^2 = x^2 + y^2) :
    q*C*z*z ≤ p*U + q*V := by
  have hu : 0 ≤ U := le_trans (by rw [mul_assoc,← sq]; positivity) hf
  rw [mul_assoc _ z,← sq,he]
  calc
    _ = q*(C*x*x) + q*(C*y*y) := by ring
    _ ≤ _ := add_le_add ((mul_le_mul_of_nonneg_left hf hq.le).trans
      (mul_le_mul_of_nonneg_right hp hu)) (mul_le_mul_of_nonneg_left hb hq.le)

lemma coercive (b : Setup g h R) (S : Wall.System g h u) (hη : η ∈ Ico (0:ℝ) 1) :
    Lower (E:=space b) (energy b S η) := by
  obtain ⟨C,hC,hl⟩ := S.coercive
  have hr : 0 < ReflectLevel.right η := half_pos (sub_pos.mpr hη.2)
  have hw : ReflectLevel.right η ≤ ReflectLevel.left η := by
    unfold ReflectLevel.left ReflectLevel.right
    linarith [hη.1]
  refine ⟨ReflectLevel.right η * C,mul_pos hr hC,fun x => ?_⟩
  exact lower_real hr hw hC (hl (front b x)) (hl (back b x)) (size x)

lemma form (b : Setup g h R) (S : Wall.System g h u) (hη : η ∈ Ico (0:ℝ) 1) :
    RayMin.CompactForm (E:=space b) (F:=Target g) (energy b S η) (injection b η) :=
  ⟨coercive b S hη,symmetry S η,compact b S η⟩

end Tangential.PairSpace
