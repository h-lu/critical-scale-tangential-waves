module
public import Proofs.WaveTrial.Guards
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A normal cutoff for which the loss outside the core is absorbed up to any prescribed power. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


def bump : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def rise (h s : ℝ) := 1 - bump (√h*s)
def angle (k : ℕ) (h s : ℝ) := π/2 * rise h s ^ (k+1)
def window (k : ℕ) (h : ℝ) : Field := fun x => cos (angle k h x.1)

lemma angle_smooth (k : ℕ) (h : ℝ) : ContDiff ℝ ∞ (angle k h) := by
  have hc : ContDiff ℝ ∞ bump := bump.contDiff
  unfold angle rise
  fun_prop

lemma angle_inner (k : ℕ) (hs : |√h*s| ≤ 1/8) : angle k h s = 0 := by
  have hb : bump (√h*s) = 1 := bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]; exact hs)
  simp [angle,rise,hb]

lemma angle_out (k : ℕ) (hs : 1/4 ≤ |√h*s|) : angle k h s = π/2 := by
  have hb : bump (√h*s) = 0 := bump.zero_of_le_dist (by
    rw [Real.dist_eq,sub_zero]; exact hs)
  simp [angle,rise,hb]

lemma angle_deriv (k : ℕ) (h s : ℝ) :
    deriv (angle k h) s = -(π/2*(k+1)*deriv bump (√h*s))*√h*rise h s ^ k := by
  have hb : ContDiff ℝ ∞ bump := bump.contDiff
  have hc := ((hb.differentiable (by simp) (√h*s)).hasDerivAt.comp s
    ((hasDerivAt_id' s).const_mul √h))
  have hd := (((hc.const_sub 1).pow (k+1)).const_mul (π/2)).deriv
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Function.comp_def,Pi.pow_apply] at hd
  unfold angle rise
  rw [hd]
  ring

lemma absorb (k : ℕ) (hD : 0 ≤ D) (hq : r ∈ Icc (0:ℝ) 1) :
    D * (r^k)^2 ≤ sin (π/2*r^(k+1))^2 + D^(k+1) := by
  have hh := hq.1
  rcases le_total D (r^2) with he|he
  · have hl := Real.le_sin_mul (pow_nonneg hh (k+1)) (pow_le_one₀ hh hq.2)
    calc
      _ ≤ r^2*(r^k)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = (r^(k+1))^2 := by rw [pow_succ]; ring
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hl 2).trans
        (le_add_of_nonneg_right (by positivity))
  rw [← pow_mul,mul_comm k, pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) he k) hD)
  rw [← pow_succ']
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma angle_bound (k : ℕ) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → ∀ s : ℝ,
      deriv (angle k h) s ^ 2 ≤ sin (angle k h s)^2 + C*h^(k+1) := by
  have hb : ContDiff ℝ ∞ bump := bump.contDiff
  obtain ⟨B,hB⟩ := bump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hb.continuous_deriv (by simp))
  let D := (π/2*(k+1)*(|B|+1))^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D^(k+1),by positivity,fun h hh s => ?_⟩
  have hr : rise h s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr bump.le_one,sub_le_self _ bump.nonneg⟩
  have hc := hB (√h*s)
  rw [Real.norm_eq_abs] at hc
  have hd : (π/2*(k+1)*deriv bump (√h*s))^2 ≤ D := by
    unfold D
    rw [← sq_abs,abs_mul,abs_of_pos (show 0 < π/2*(k+1) by positivity)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (hc.trans ((le_abs_self B).trans (by linarith))) (by positivity)) _
  rw [angle_deriv,mul_pow,mul_pow,neg_sq,sq_sqrt hh.le,← mul_pow D h]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hh.le)
    (sq_nonneg _)).trans (absorb k (mul_nonneg hD.le hh.le) hr)

end Tangential.WaveCut
