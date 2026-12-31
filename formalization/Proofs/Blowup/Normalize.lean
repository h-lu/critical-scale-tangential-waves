module
public import Proofs.Blowup.Turn
public import Proofs.Interface.Scale

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} (hg : g.Admissible) {y t : ℝ} {u : Field}

def mapPoint (hg : g.Admissible) (y t : ℝ) (z : Pt) : Pt :=
  turn (direction hg y) (move (-t/g.κ y,0) (third (g.κ y))⁻¹ z)

def scaled (hg : g.Admissible) (y t : ℝ) (u : Field) : Field :=
  (twoThirds (g.κ y))⁻¹ • lens (-t/g.κ y,0) (third (g.κ y))⁻¹
    (u ∘ turn (direction hg y))

lemma scaled_value (z : Pt) :
    scaled hg y t u z = (twoThirds (g.κ y))⁻¹ * u (mapPoint hg y t z) := rfl

lemma factor (h : 0 < t) : third t * twoThirds t = t := by
  rw [← third_sq h,← pow_succ',third_cube h]

lemma scaled_affine (z : Pt) :
    affine g y t (mapPoint hg y t z) = twoThirds (g.κ y) * z.1 := by
  rw [mapPoint,affine_turn]
  change t + g.κ y * (-t/g.κ y + (third (g.κ y))⁻¹ * z.1) = _
  have hp := hg.pos y
  have hk := third_pos hp
  field_simp
  linear_combination -z.1 * factor hp

lemma origin :
    mapPoint hg y t (t / twoThirds (g.κ y),0) = 0 := by
  have hp := hg.pos y
  have hk := third_pos hp
  have hb := twoThirds_pos hp
  have h : move (-t/g.κ y,0) (third (g.κ y))⁻¹ (t / twoThirds (g.κ y),0) = 0 := by
    ext
    · change -t/g.κ y + (third (g.κ y))⁻¹ * (t / twoThirds (g.κ y)) = 0
      field_simp
      linear_combination -t * factor hp
    · simp [move]
  simp [mapPoint,h,turn]

lemma scaled_lap (hu : ContDiff ℝ 2 u) (z : Pt) :
    lap (scaled hg y t u) z = (twoThirds (g.κ y))⁻¹ ^ 2 * lap u (mapPoint hg y t z) := by
  have hd := hu.comp ((turn_smooth (direction hg y)).of_le (by simp))
  rw [scaled,lap_smul,lens_lap hd,lap_turn _ hu,inv_pow,third_sq (hg.pos y)]
  simp only [Pi.smul_apply,smul_eq_mul,sq,mul_assoc]
  rfl

lemma Profile.matched (hu : Profile g y t u) : Matched (scaled hg y t u) := by
  have hb := twoThirds_pos (hg.pos y)
  refine ⟨?_,?_,?_⟩
  · exact (lens_smooth (hu.reg.comp ((turn_smooth (direction hg y)).of_le (by simp)))
      (-t/g.κ y,0) (third (g.κ y))⁻¹).const_smul (twoThirds (g.κ y))⁻¹
  · intro z
    rw [scaled_lap hg hu.reg,scaled_value,hu.pde,scaled_affine]
    field_simp
    ring
  · obtain ⟨C,hC⟩ := hu.bounded
    refine ⟨(twoThirds (g.κ y))⁻¹ * C,fun z _ => ?_⟩
    have he := hC (mapPoint hg y t z)
    rw [scaled_affine,abs_mul,abs_of_pos hb] at he
    dsimp only
    rw [scaled_value,← inv_mul_cancel_left₀ hb.ne' (|z.1|),← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hb)]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hb.le)

end Tangential.Wall.Blowup
