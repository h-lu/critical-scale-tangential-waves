module
public import Proofs.Small.Variation

/-! The exact, corrected angular frequency decreases with a uniform
lower bound on the secant slope in absolute value. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Galerkin Real Set Certificate.Chart
open scoped NNReal
variable {c : Cells} {b : Frame c tau} {t u : ℝ} {x y : Triple}

lemma Solved.compare (ht : t ∈ seg) (hu : u ∈ seg)
    (hx : Solved b t x) (hy : Solved b u y) :
    ‖x-y‖ ≤ 3/100 * |t-u| := by
  have he : linear b t (x-y) = (rhs b t x-rhs b t y) + (rhs b t y-rhs b u y) -
      (linear b t y-linear b u y) := by
    rw [linear_sub,hx.eqn,hy.eqn]
    abel
  have ho : (linear b t (x-y)).2.2 = 0 := by
    have hh : (linear b t y).2.2 = (linear b u y).2.2 :=
      Eq.refl (inner ℝ (b.R y.2.1) (b.R (G b)))
    rw [linear_sub,hx.eqn,Prod.snd_sub,Prod.snd_sub,hh,hy.eqn,rhs_zero,rhs_zero,sub_zero]
  have hn := inverse_bound ht ((good b).sub_mem hx.mem hy.mem) ho
  rw [he] at hn
  have hl := rhs_lip b ht hx.bound hy.bound
  have hv := rhs_var b ht hu hy.bound
  have hr := (linear_lip b ht hu y).trans (mul_le_mul_of_nonneg_left hy.bound (by positivity))
  have hh := (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add hl hv)) hr)
  unfold rad at hh
  linarith only [hn,hh,abs_nonneg (t-u)]

variable (b)
lemma sol_lip (ht : t ∈ seg) (hu : u ∈ seg) : ‖sol b t-sol b u‖ ≤ 3/100 * |t-u| :=
  Solved.compare ht hu (solution b ht) (solution b hu)

lemma sol_cont : ContinuousOn (sol b) seg := by
  apply LipschitzOnWith.continuousOn (K:=(3/100:ℝ≥0))
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
  rw [dist_eq_norm,Real.dist_eq]
  push_cast
  exact sol_lip b ht hu

def rate (t : ℝ) := chart.freq t + (sol b t).2.2
def k (t : ℝ) := √(rate b t)

lemma scalar_bound (ht : t ∈ seg) : |(sol b t).2.2| ≤ 1/10^4 :=
  (tri_le.mp (solution b ht).bound).2.2

lemma rate_range (ht : t ∈ seg) : 2 ≤ rate b t ∧ rate b t ≤ 3 := by
  rw [rate]
  constructor <;> linarith only [(freq_range ht).1,(freq_range ht).2,
    (abs_le.mp (scalar_bound b ht)).1,(abs_le.mp (scalar_bound b ht)).2]

lemma rate_falls (ht : t ∈ seg) (hu : u ∈ seg) (htu : t ≤ u) :
    4/10*(u-t) ≤ rate b t-rate b u ∧ rate b t-rate b u ≤ u-t := by
  have hl : |(sol b t).2.2-(sol b u).2.2| ≤ 3/100*|t-u| :=
    (tri_le.mp (sol_lip b ht hu)).2.2
  rw [abs_of_nonpos (sub_nonpos.mpr htu),neg_sub] at hl
  rw [rate,rate]
  constructor <;> linarith only [(freq_slope ht hu htu).1,(freq_slope ht hu htu).2,
    (abs_le.mp hl).1,(abs_le.mp hl).2,htu]

lemma k_sq (ht : t ∈ seg) : k b t^2 = rate b t :=
  sq_sqrt (by linarith only [(rate_range b ht).1])

lemma k_range (ht : t ∈ seg) : 1 ≤ k b t ∧ k b t ≤ 2 := by
  have hm := rate_range b ht
  exact ⟨(le_sqrt zero_le_one (by linarith only [hm.1])).mpr (by linarith only [hm.1]),
    sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hm.2]⟩⟩

lemma k_pos (ht : t ∈ seg) : 0 < k b t := zero_lt_one.trans_le (k_range b ht).1

lemma k_falls (ht : t ∈ seg) (hu : u ∈ seg) (htu : t ≤ u) :
    (u-t)/10 ≤ k b t-k b u ∧ k b t-k b u ≤ u-t := by
  have h := rate_falls b ht hu htu
  rw [← k_sq b ht,← k_sq b hu] at h
  obtain ⟨a,d⟩ := k_range b ht
  obtain ⟨a',d'⟩ := k_range b hu
  have he : 0 ≤ k b t-k b u := sub_nonneg.mpr (le_of_sq_le_sq
    (by linarith only [h.1,htu]) (k_pos b ht).le)
  constructor
  · linarith only [h.1,mul_le_mul_of_nonneg_right (add_le_add d d') he]
  linarith only [h.2,mul_le_mul_of_nonneg_right (add_le_add a a') he,he]

lemma k_lip (ht : t ∈ seg) (hu : u ∈ seg) : |k b t-k b u| ≤ |t-u| := by
  rcases le_total t u with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
    constructor <;> linarith only [h,(k_falls b ht hu h).1,(k_falls b ht hu h).2]
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
  constructor <;> linarith only [h,(k_falls b hu ht h).1,(k_falls b hu ht h).2]

lemma k_cont : ContinuousOn (k b) seg := by
  apply LipschitzOnWith.continuousOn (K:=1)
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using k_lip b ht hu

lemma crossing : ∃ t ∈ Ioo (193/1000:ℝ) (195/1000), k b t = 1620/1000 := by
  have hl : 193/1000 ∈ seg := by norm_num [seg]
  have hr : 195/1000 ∈ seg := by norm_num [seg]
  apply intermediate_value_Ioo' (by norm_num : (193:ℝ)/1000 ≤ 195/1000)
    ((k_cont b).mono (Icc_subset_Icc hl.1 hr.2))
  have ha := k_sq b hl
  have hd := k_sq b hr
  rw [rate] at ha hd
  constructor
  · nlinarith only [hd,freq_at_right,(abs_le.mp (scalar_bound b hr)).2,k_pos b hr]
  nlinarith only [ha,freq_at_left,(abs_le.mp (scalar_bound b hl)).1,k_pos b hl]

end Tangential.Small
