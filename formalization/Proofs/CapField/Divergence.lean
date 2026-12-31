module
public import Proofs.CapField.Coefficients

/-! The lower order metric terms and the small change of principal coefficient in flat coordinates. -/
@[expose] public noncomputable section
namespace Tangential.CapField
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry Wall Wall.Layer WaveTubeJets

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f w F G : Field}
    {X Y z : Pt} {i j k m : ℕ}

variable {M : Field}

def perturb (M u : Field) : Field := fun x =>
  (M x - (M x)⁻¹) * dx (dx u) x + (dx M x / M x^2) * dx u x - dy M x * dy u x

lemma momentum_d (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u) (hp : M x ≠ 0) :
    dx (momentum M u) x =
      (dx (dx u) x * M x - dx u x * dx M x) / M x^2 :=
  ((slice_x (diff_dx (c2 hu)) x).div (slice_x (hm.differentiable (by simp)) x) hp).deriv

lemma expand (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u) (hp : M x ≠ 0) (F : Field) :
    force M F u x = M x*((2*F x-u x)*u x - lap u x) + perturb M u x := by
  rw [force,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,Pi.mul_apply,momentum_d hm hu hp,normal,dy_mul (hm.differentiable (by simp))
    (diff_dy (c2 hu)),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,lap,Pi.add_apply,perturb]
  field_simp
  ring

lemma perturb_sub (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (M : Field) :
    perturb M (u-v) = perturb M u - perturb M v := by
  funext x
  simp only [perturb,dx_sub (hu.differentiable (by simp)) (hv.differentiable (by simp)),
    dy_sub (hu.differentiable (by simp)) (hv.differentiable (by simp)),
    dx_sub (diff_dx (c2 hu)) (diff_dx (c2 hv)),Pi.sub_apply]
  ring

lemma difference (hm : ContDiff ℝ ∞ M) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hp : M x ≠ 0) (F : Field) :
    M x * (lap (u-v) x - (2*F x-u x-v x)*(u-v) x) =
      perturb M (u-v) x - (force M F u x-force M F v x) := by
  rw [lap_sub (c2 hu).contDiffAt (c2 hv).contDiffAt,perturb_sub hu hv,expand hm hu hp,
    expand hm hv hp,Pi.sub_apply,Pi.sub_apply]
  ring

lemma pert_est (hm : 1/2 ≤ M x) (h₁ : |M x - 1| ≤ e) (h₂ : |dx M x| ≤ e)
    (h₃ : |dy M x| ≤ e) (u : Field) :
    |perturb M u x| ≤ 4*e*(|dx (dx u) x| + |dx u x| + |dy u x|) := by
  have hp : 0 < M x := by linarith
  have he := (abs_nonneg _).trans h₁
  have hi : |1 - (M x)⁻¹| ≤ 2*e := by
    rw [show 1-(M x)⁻¹ = (M x-1)/M x by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [h₁,mul_le_mul_of_nonneg_left hm he]
  have hk : |M x-(M x)⁻¹| ≤ 4*e :=
    (abs_sub_le _ 1 _).trans (by linarith only [h₁,hi,he])
  have hl : |dx M x / M x^2| ≤ 4*e := by
    have hs : 1/4 ≤ M x^2 := by nlinarith only [hm]
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    linarith only [h₂,mul_le_mul_of_nonneg_left hs he]
  rw [perturb,mul_add,mul_add]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he,h₃]) (abs_nonneg _)

end Tangential.CapField
