module
public import Proofs.Small.Correction

/-! Dependence of the linearization on the parameter, on the
fixed graph and mass spaces. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart
variable {c : Cells} (b : Frame c tau) {t u : ℝ}

lemma prod_lip (s : Bool) (ht : t ∈ seg) (hu : u ∈ seg) (x : Space) :
    ‖b.prod (state b s t) x-b.prod (state b s u) x‖ ≤ |t-u| * ‖x‖ := by
  have hh := prod_bound b (state b s t-state b s u) x
  rw [map_sub b.prod,sub_apply,map_sub b.B] at hh
  exact hh.trans (mul_le_mul ((verified s).B_lip b ht hu) (b.R_bound x)
    (norm_nonneg _) (abs_nonneg _))

lemma P_lip (ht : t ∈ seg) (hu : u ∈ seg) (x : Space) :
    ‖curP b t x-curP b u x‖ ≤ 3*|t-u| * ‖x‖ := by
  have he : curP b t x-curP b u x = (chart.freq t-chart.freq u) • b.angularOp x -
      (2:ℝ) • (b.prod (X b t) x - b.prod (X b u) x) := by
    simp only [curP,P_apply,main_apply,smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hf := mul_le_mul (freq_lip ht hu) (K_norm b x) (norm_nonneg _) (by positivity)
  have hh : ‖b.prod (X b t) x - b.prod (X b u) x‖ ≤ |t-u| * ‖x‖ :=
    prod_lip b false ht hu x
  linarith only [hh,hf,mul_nonneg (abs_nonneg (t-u)) (norm_nonneg x)]

lemma coupling_lip (ht : t ∈ seg) (hu : u ∈ seg) (x : Space) :
    ‖(2*t) • b.prod (Y b t) x-(2*u) • b.prod (Y b u) x‖ ≤ 5*|t-u| * ‖x‖ := by
  have he : (2*t) • b.prod (Y b t) x-(2*u) • b.prod (Y b u) x =
      (2*t) • (b.prod (Y b t) x - b.prod (Y b u) x) +
        (2*(t-u)) • b.prod (Y b u) x := by module
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (by norm_num) ht.1),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : ‖b.prod (Y b t) x - b.prod (Y b u) x‖ ≤ |t-u| * ‖x‖ := prod_lip b true ht hu x
  have hl := mul_le_mul (show 2*t ≤ 2/5 by linarith only [ht.2]) hh (norm_nonneg _) (by norm_num)
  have hr := mul_le_mul_of_nonneg_left ((Y_prod b hu x).trans
    (mul_le_mul_of_nonneg_left (b.R_bound x) (by norm_num : (0:ℝ) ≤ 181/100))) (abs_nonneg (t-u))
  linarith only [hl,hr,mul_nonneg (abs_nonneg (t-u)) (norm_nonneg x)]

lemma angular_lip (s : Bool) (ht : t ∈ seg) (hu : u ∈ seg) (x : Triple) :
    ‖x.2.2 • b.angularOp (state b s t)-x.2.2 • b.angularOp (state b s u)‖ ≤
      2*|t-u| * ‖x‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul ((verified s).K_lip b ht hu) (tri_norm x).2.2 (abs_nonneg _) (by positivity)

lemma linear_lip (ht : t ∈ seg) (hu : u ∈ seg) (x : Triple) :
    ‖linear b t x-linear b u x‖ ≤ 10*|t-u| * ‖x‖ := by
  obtain ⟨ha,hv,_⟩ := tri_norm x
  have hp : 0 ≤ 3*|t-u| := by positivity
  refine tri_le.mpr ⟨?_,?_,by simp only [linear,Prod.snd_sub,sub_self,abs_zero]; positivity⟩
  · change ‖lin₁ b t x-lin₁ b u x‖ ≤ _
    rw [lin₁,lin₁,add_sub_add_comm,sub_sub_sub_comm]
    refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (angular_lip b false ht hu x)).trans ?_)
    have hl := (P_lip b ht hu x.1).trans (mul_le_mul_of_nonneg_left ha hp)
    have hr := (coupling_lip b ht hu x.2.1).trans
      (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 5*|t-u|))
    linarith only [hl,hr]
  change ‖lin₂ b t x-lin₂ b u x‖ ≤ _
  rw [lin₂,lin₂,add_sub_add_comm,sub_sub_sub_comm]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (angular_lip b true ht hu x)).trans ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := (P_lip b ht hu x.2.1).trans (mul_le_mul_of_nonneg_left hv hp)
  have hr : ‖b.prod (Y b t) x.1 - b.prod (Y b u) x.1‖ ≤ |t-u| * ‖x‖ :=
    (prod_lip b true ht hu x.1).trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  linarith only [hl,hr,mul_nonneg (abs_nonneg (t-u)) (norm_nonneg x)]

end Tangential.Small
