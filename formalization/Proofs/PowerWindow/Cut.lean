module
public import Proofs.PowerWindow.Guard

/-! Smooth square cutoffs and a lower bound for the surviving part of the normalized wave. -/
@[expose] public noncomputable section
namespace Tangential.PowerWindow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PowerSelect PowerNorm TubeMeasure ModeScale
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {h ρ k y Z t T s B K C : ℝ}
  {u V R f : Field} {p : Pt} {P : Wall.Layer.Patch g} {l j n : ℕ}

variable {M : ℝ} {q : Line}

def cut (hq : Guard ρ T M q) (hf : ContDiff ℝ ∞ f) : PowerForm.D :=
  PowerForm.compact ((tensor_test hq.reg hq.reg).1.mul hf)
    (tensor_test hq.reg hq.reg).2.1.mul_right

lemma cut_apply (hq : Guard ρ T M q) (hf : ContDiff ℝ ∞ f) (p : Pt) :
    (cut hq hf).val p = tensor q q p * f p := rfl

lemma first_off (hq : Guard ρ T M q) (hs : s ∉ span ρ T) : deriv q s = 0 := by
  rw [(hq.off s hs).deriv_eq,deriv_zero]
  rfl

lemma abs_mask (hq : Guard ρ T M q) (p : Pt) : |tensor q q p| ≤ 1 := by
  rw [tensor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.bound _)).trans (hq.bound _)

lemma mask_dx (hq : Guard ρ T M q) (p : Pt) : |dx (tensor q q) p| ≤ M/T := by
  rw [dx_tensor,tensor,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hq.bound _)).trans (hq.first _)

lemma mask_dy (hq : Guard ρ T M q) (p : Pt) : |dy (tensor q q) p| ≤ M/T := by
  rw [dy_tensor,tensor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq.bound _)).trans (hq.first _)

lemma keep (P : Wall.Layer.Patch g) (hh : 0 < h) (hρ : 0 < ρ) (ht : 0 < t)
    (hw : Confining g h u k t) (hT : 4 ≤ T) (hq : Guard ρ T M q)
    (hf : ContDiffOn ℝ ∞ f g.closed) (hp : p ∈ region g ρ h 1) (y Z : ℝ) :
    wave P ρ h y Z f p ^ 2 ≤
    (cut hq (smooth_wave P hf ρ h y Z)).val p ^ 2 +
      4 / (t*T) * density g ρ h y Z u k f p := by
  have hn := weighted P hh hw (region_cover y hp) Z f
  have h₀ : 0 ≤ density g ρ h y Z u k f p := le_trans (by positivity) hn
  have hT' : 0 < T := by linarith
  by_cases hx : |p.1| ≤ ρ*T/4
  · have hy : |p.2| ≤ ρ*T/4 := (abs_le.mpr hp.2).trans
      (by linarith only [mul_le_mul_of_nonneg_left hT hρ.le])
    rw [cut_apply,tensor,hq.one _ hx,hq.one _ hy,one_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have ha : T/4 < |ρ⁻¹*p.1| := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hρ),lt_inv_mul_iff₀ hρ,← mul_div_assoc]
    exact not_le.mp hx
  have hb : 1 ≤ 4/(t*T) * (1+t*|ρ⁻¹*p.1|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < t*T)]
    linarith only [mul_lt_mul_of_pos_left ha ht]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact (le_mul_of_one_le_left (sq_nonneg _) hb).trans
    (le_trans (le_of_eq (mul_assoc ..)) (mul_le_mul_of_nonneg_left hn (by positivity)))

end Tangential.PowerWindow
