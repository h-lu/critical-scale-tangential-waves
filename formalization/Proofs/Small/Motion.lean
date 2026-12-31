module
public import Proofs.Small.Least

/-! Continuity in the fixed angle and a local Lipschitz estimate
away from zero amplitude. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart Real
open scoped NNReal
variable {c : Cells} (b : Frame c tau) {t u : ℝ}

lemma even_lip (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖b.B (evenPart b t)-b.B (evenPart b u)‖ ≤ 2*|t-u| := by
  have hh : ‖b.B (X b t)-b.B (X b u)‖ ≤ |t-u| := verifiedX.B_lip b ht hu
  have hv : ‖(sol b t).1-(sol b u).1‖ ≤ 3/100*|t-u| := (tri_le.mp (sol_lip b ht hu)).1
  rw [evenPart,evenPart,map_add,map_add,add_sub_add_comm,← map_sub b.B (sol b t).1]
  exact (norm_add_le ..).trans ((add_le_add hh (sup3 b _)).trans
    (by linarith only [hv,abs_nonneg (t-u)]))

lemma odd_lip (ht : t ∈ seg) (hu : u ∈ seg) :
    ‖b.B (oddPart b t)-b.B (oddPart b u)‖ ≤ 2*|t-u| := by
  have hh : ‖b.B (Y b t)-b.B (Y b u)‖ ≤ |t-u| := verifiedY.B_lip b ht hu
  have hv : ‖(sol b t).2.1-(sol b u).2.1‖ ≤ 3/100*|t-u| := (tri_le.mp (sol_lip b ht hu)).2.1
  rw [oddPart,oddPart,map_add,map_add,add_sub_add_comm,← map_sub b.B (sol b t).2.1]
  exact (norm_add_le ..).trans ((add_le_add hh (sup3 b _)).trans
    (by linarith only [hv,abs_nonneg (t-u)]))

lemma part_cont {f : ℝ → SupField} (h : ∀ {t u}, t ∈ seg → u ∈ seg →
    ‖f t-f u‖ ≤ 2*|t-u|) : ContinuousOn f seg := by
  apply LipschitzOnWith.continuousOn (K:=2)
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
  rw [dist_eq_norm,Real.dist_eq,NNReal.coe_ofNat]
  exact h ht hu

lemma angular_cont : ContinuousOn (angular b) seg := by
  rw [show angular b = fun t => b.B (evenPart b t) + √t • b.B (oddPart b t) from funext
    (angular_eq b)]
  exact (part_cont (f:=fun t => b.B (evenPart b t)) (even_lip b)).add
    (continuous_sqrt.continuousOn.smul
      (part_cont (f:=fun t => b.B (oddPart b t)) (odd_lip b)))

lemma odd_size (ht : t ∈ seg) : ‖b.B (oddPart b t)‖ ≤ 2 := by
  have h₀ : ‖b.B (G b)‖ ≤ 181/100 := Y_size b start
  linarith only [norm_le_norm_sub_add (b.B (oddPart b t)) (b.B (G b)),close_odd b ht,h₀]

lemma sqrt_le_one (ht : t ∈ seg) : √t ≤ 1 :=
  sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [ht.2]⟩

lemma root_lip (ht : 0 < t) (hu : u ∈ seg) :
    |√t-√u| ≤ (√t)⁻¹ * |t-u| := by
  have hh : |t-u| = (√t+√u)*|√t-√u| := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg t) (sqrt_nonneg u)),← abs_mul,
      ← sq_sub_sq,Real.sq_sqrt ht.le,Real.sq_sqrt hu.1]
  rw [hh,le_inv_mul_iff₀ (sqrt_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg _)) (abs_nonneg _)

lemma angular_lip_at (ht : t ∈ seg) (hp : 0 < t) (hu : u ∈ seg) :
    ‖angular b t-angular b u‖ ≤ (4+2*(√t)⁻¹)*|t-u| := by
  rw [angular_eq,angular_eq,add_sub_add_comm,show
    √t • b.B (oddPart b t) - √u • b.B (oddPart b u) =
      √t • (b.B (oddPart b t)-b.B (oddPart b u)) + (√t-√u) • b.B (oddPart b u) by
        ext p; simp only [sub_apply,add_apply,_root_.smul_apply,smul_eq_mul]; ring]
  refine (norm_add_le ..).trans ((add_le_add (even_lip b ht hu) (norm_add_le ..)).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  have hh := (mul_le_of_le_one_left (norm_nonneg _) (sqrt_le_one ht)).trans (odd_lip b ht hu)
  have he := mul_le_mul (root_lip hp hu) (odd_size b hu) (norm_nonneg _) (by positivity)
  linarith only [hh,he]

end Tangential.Small
