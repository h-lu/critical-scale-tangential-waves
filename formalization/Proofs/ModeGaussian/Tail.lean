module
public import Proofs.ModeGaussian.Kernel

/-! Uniform normal majorants for the cutoff Gaussian and its tangential derivative. -/
@[expose] public noncomputable section
namespace Tangential.ModeGaussian
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeScale ModeIntegral ModeAxis ModeTrack
open Wall.Blowup Reflection

variable {g : Geometry} {c : Cells} {h a ρ y s t L B η S : ℝ} {ξ : Line}
  {P : Wall.Layer.Patch g} {H Y Z E D : Steps} {Q : ℕ → Pt} {F R₀ : Solutions}
  {f R : Field} {p : Pt}

def tests (g : Geometry) (c : Cells) (ξ : Line) (ρ : ℝ) (H Y : Steps) : Solutions :=
  fun n => test g c ξ ρ (H n) (Y n)

lemma cutoff_bound (hξ : GaussianCutoff ξ) : ∃ C > 0, ∀ t, |ξ t| ≤ C := by
  have hk : HasCompactSupport ξ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:=(-2:ℝ)) (b:=2)) (fun _ hx => Ioo_subset_Icc_self (hξ.2.2.1 (subset_tsupport _ hx)))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hξ.1.continuous
  exact ⟨|C|+1,by positivity,fun t => by rw [← Real.norm_eq_abs]
                                         exact ((hC t).trans (le_abs_self C)).trans (lt_add_one _).le⟩

lemma fall (hg : g.Admissible) (hc : c.Lines) (hρ : 0 < ρ) (hξ : GaussianCutoff ξ) (H Y : Steps) :
    ModeBounds.Fall (tests g c ξ ρ H Y) := by
  obtain ⟨C,hC,hb⟩ := cutoff_bound hξ
  obtain ⟨M,hM,he⟩ := Rank.e_decay.2 1 one_pos
  obtain ⟨z,hz⟩ := hg.k_min
  have hp := ModeAxis.positive hg hc
  refine ⟨g.b c z*ρ⁻¹,C*M,mul_pos (hp _) (inv_pos.mpr hρ),mul_pos hC hM,
    Eventually.of_forall fun n p => ?_⟩
  let u := atLine ρ (H n) (Y n) p.2
  have hm : g.b c z ≤ g.b c u :=
    mul_le_mul_of_nonneg_left (third_mono (hg.pos z) (hz u)) (sqrt_nonneg _)
  rw [tests,test,abs_mul,mul_assoc]
  refine mul_le_mul (hb _) ((he () (g.b c u*(ρ⁻¹*p.1),0)).trans ?_) (abs_nonneg _) hC.le
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hM.le
  rw [abs_mul,abs_mul,abs_of_pos (hp _),abs_of_pos (inv_pos.mpr hρ)]
  linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (inv_pos.mpr hρ).le (abs_nonneg p.1))]

lemma square (hh : 0 < h) (hs : s ∈ ReflectLift.band h) : h*s^2 ≤ 4 := by
  have hb := (le_div_iff₀ (sqrt_pos.mpr hh)).mp (abs_le.mpr hs)
  have he := pow_le_pow_left₀ (by positivity) hb 2
  rwa [mul_pow,sq_abs,sq_sqrt hh.le,mul_comm,show (2:ℝ)^2 = 4 by norm_num] at he

lemma tangent_fall (hg : g.Admissible) (hc : c.Lines) (hρ : 0 < ρ) (hξ : GaussianCutoff ξ)
    (hh : ∀ n, 0 < H n) (Y : Steps) :
    ModeBounds.Fall (fun n => dy (tests g c ξ ρ H Y n)) := by
  obtain ⟨a,C,ha,hC,he⟩ := fall hg hc hρ hξ H Y
  obtain ⟨M,hM,hm⟩ := (regular hg c).bounds 0
  obtain ⟨N,hN,hn⟩ := (regular hg c).bounds 1
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at hm hn
  refine ⟨a,(6/5*M*N/ρ*4)*C,ha,by positivity,?_⟩
  filter_upwards [he] with n hi p
  by_cases hp : ρ⁻¹*p.1 ∈ ReflectLift.band (H n)
  · rw [tests,tangent hg,abs_mul,mul_assoc (6/5*M*N/ρ*4)]
    refine mul_le_mul ?_ (hi p) (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_div,abs_mul,abs_mul,abs_of_pos hρ,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<6/5),
      abs_of_nonneg (mul_nonneg (hh n).le (sq_nonneg _))]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hm _) (by norm_num)) (hn _) (abs_nonneg _)
        (by positivity)) hρ.le) (square (hh n) hp) (by have := hh n; positivity) (by positivity)
  rw [tests,(cut hξ (hh n) g c ρ (Y n)).tangent p hp,abs_zero]
  positivity

end Tangential.ModeGaussian
