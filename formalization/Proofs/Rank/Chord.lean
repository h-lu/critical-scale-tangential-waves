module
public import Proofs.Rank.Potential
public import Proofs.Mixture.Gaussian

/-! A quadratic envelope for every point of an element. -/
@[expose] public noncomputable section
namespace Tangential.Rank
open Set

lemma E_eq : Egauss = gaussian (6/5) := by
  ext s; unfold Egauss gaussian; congr 1; ring
lemma E_pos (x : ℝ) : 0 < Egauss x := Real.exp_pos _
lemma E_le (x : ℝ) : Egauss x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
lemma E_deriv (x : ℝ) : HasDerivAt Egauss (-(6/5)*x*Egauss x) x := by
  rw [E_eq]; exact gaussian_deriv _ _
lemma E_cont : Continuous Egauss := continuous_iff_continuousAt.mpr fun x => (E_deriv x).continuousAt

lemma E_second (x : ℝ) : |(36/25*x^2-6/5)*Egauss x| ≤ 12/5 := by
  have h : 3*x^2/5*Egauss x ≤ 1 := by
    have ha := Real.add_one_le_exp (3*x^2/5)
    unfold Egauss
    rw [show -3*x^2/5 = -(3*x^2/5) by ring,Real.exp_neg,← div_eq_mul_inv]
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  exact abs_le.mpr ⟨by nlinarith [E_le x,mul_nonneg (sq_nonneg x) (E_pos x).le],
    by nlinarith [E_pos x]⟩

lemma E_convex (σ : ℝ) (h : |σ| ≤ 1) : ConvexOn ℝ univ (fun x => σ*Egauss x + 6/5*x^2) := by
  let f := fun x => σ*Egauss x + 6/5*x^2
  let g := fun x => σ*(-(6/5)*x*Egauss x) + 12/5*x
  have hg (x) : HasDerivAt f (g x) x := by
    convert ((E_deriv x).const_mul σ).add (((hasDerivAt_id' x).fun_pow 2).const_mul (6/5)) using 1
    simp [g]; ring
  have hd : deriv f = g := funext fun x => (hg x).deriv
  have hk (x) : HasDerivAt (deriv f) (σ*((36/25*x^2-6/5)*Egauss x)+12/5) x := by
    rw [hd]
    convert ((((hasDerivAt_id' x).const_mul (-(6/5))).mul (E_deriv x)).const_mul σ).add
      ((hasDerivAt_id' x).const_mul (12/5)) using 1
    ring
  refine convexOn_of_deriv2_nonneg' (convex_univ) (f := f)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hk x).differentiableAt.differentiableWithinAt) ?_
  intro x _
  rw [Function.iterate_succ_apply,Function.iterate_one,(hk x).deriv]
  have hl := mul_le_mul h (E_second x) (abs_nonneg _) zero_le_one
  rw [← abs_mul] at hl
  linarith [(abs_le.mp hl).1]

def slope (u v : ℝ) := 96*(v-u)
def chord (a u v : ℝ) : Line := fun x => u+(x-a)*slope u v
lemma chord_cont (a u v : ℝ) : Continuous (chord a u v) := by unfold chord; fun_prop

lemma E_chord {a x u v : ℝ} (hx : x ∈ Icc a (a+1/96))
    (hu : |Egauss a-u| ≤ 2/1000000) (hv : |Egauss (a+1/96)-v| ≤ 2/1000000) :
    |Egauss x-chord a u v x| ≤ 1/25000 := by
  let t := 96*(x-a)
  have ht : 0 ≤ t := by unfold t; linarith [hx.1]
  have hs : 0 ≤ 1-t := by unfold t; linarith [hx.2]
  have hh (σ : ℝ) (hσ : |σ| ≤ 1) : σ*(Egauss x-chord a u v x) ≤ 1/25000 := by
    have he := (E_convex σ hσ).2 (mem_univ a) (mem_univ (a+1/96)) hs ht (by ring)
    simp only [smul_eq_mul,show (1-t)*a+t*(a+1/96)=x by unfold t; ring] at he
    have bound (b : ℝ) (hb : |b| ≤ 2/1000000) : σ*b ≤ 2/1000000 := by
      apply (le_abs_self _).trans
      rw [abs_mul,← one_mul (2/1000000:ℝ)]
      exact mul_le_mul hσ hb (abs_nonneg _) zero_le_one
    have h1 := mul_le_mul_of_nonneg_left (bound _ hu) hs
    have h2 := mul_le_mul_of_nonneg_left (bound _ hv) ht
    have h3 := sq_nonneg (2*t-1)
    unfold t chord slope at *
    linarith only [he,h1,h2,h3]
  exact abs_le.mpr ⟨by linarith [hh (-1) (by norm_num)],by simpa using hh 1 (by simp)⟩

end Tangential.Rank
