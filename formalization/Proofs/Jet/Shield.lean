module
public import Proofs.Jet.Line

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def shield (n : ℕ) (D : ℝ) : Field := fun z => rim n D z.1 + rim n D z.2

variable {n : ℕ} {D a : ℝ}

lemma shield_smooth (n : ℕ) (D : ℝ) : ContDiff ℝ ∞ (shield n D) :=
  ((rim_smooth n D).comp contDiff_fst).add ((rim_smooth n D).comp contDiff_snd)

lemma shield_lap (ha : 0 < a) (hd : 2 ≤ D) (hc : cost n ≤ a*D) (z : Pt) :
    lap (shield n D) z ≤ a * shield n D z := by
  have hdif := (rim_smooth n D).differentiable (by simp)
  have hx : dx (shield n D) = fun p => deriv (rim n D) p.1 := by
    funext p
    exact (hdif p.1).hasDerivAt.add_const (rim n D p.2) |>.deriv
  have hy : dy (shield n D) = fun p => deriv (rim n D) p.2 := by
    funext p
    exact (hdif p.2).hasDerivAt.const_add (rim n D p.1) |>.deriv
  rw [lap,hx,hy,shield,mul_add]
  exact add_le_add (rim_lap ha hd hc z.1) (rim_lap ha hd hc z.2)

lemma shield_lower (hd : 2 ≤ D) (n : ℕ) (z : Pt) :
    W z ^ n ≤ shield n D z := by
  have hD : 0 < D := by linarith
  have he (x : ℝ) : (1+|x|)^n ≤ rim n D x := by
    have hh : 1+|x| ≤ D+x^2 := by nlinarith [sq_abs x,sq_nonneg (|x|-1)]
    exact (pow_le_pow_left₀ (by positivity) hh n).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg x] : 1 ≤ D+x^2) (Nat.le_add_right n 2))
  rw [W,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,shield]
  rcases le_total |z.1| |z.2| with h|h
  · rw [max_eq_right h]
    exact (he _).trans (le_add_of_nonneg_left (by unfold rim; positivity))
  rw [max_eq_left h]
  exact (he _).trans (le_add_of_nonneg_right (by unfold rim; positivity))

lemma shield_upper (hd : 2 ≤ D) (n : ℕ) (z : Pt) :
    shield n D z ≤ 2*(D+1)^(n+2) * W z ^ (2*(n+2)) := by
  have hD : 0 < D := by linarith
  have hw := pos z
  have he (x : ℝ) (hx : ‖x‖ ≤ ‖z‖) :
      rim n D x ≤ (D+1)^(n+2) * W z ^ (2*(n+2)) := by
    rw [rim,pow_mul,← mul_pow,add_mul,one_mul]
    refine pow_le_pow_left₀ (by positivity) (add_le_add ?_ ?_) _
    · exact le_mul_of_one_le_right hD.le (one_le_pow₀ (one_le _))
    rw [← sq_abs,← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg x) (hx.trans (norm_le z)) _
  rw [shield,mul_assoc,two_mul]
  exact add_le_add (he _ (norm_fst_le _)) (he _ (norm_snd_le _))

end Tangential.Wall.Jet
