module
public import Proofs.Jet.Algebra

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

/-- A supersolution growing faster than a prescribed power. -/
def rim (n : ℕ) (D x : ℝ) := (D+x^2)^(n+2)

lemma rim_smooth (n : ℕ) (D : ℝ) : ContDiff ℝ ∞ (rim n D) := by
  unfold rim
  fun_prop

lemma rim_second (n : ℕ) (D x : ℝ) :
    deriv (deriv (rim n D)) x =
      2*(n+2)*(D+x^2)^(n+1) + 4*(n+2)*(n+1)*x^2*(D+x^2)^n := by
  have dh (y : ℝ) : HasDerivAt (fun t => D+t^2) (2*y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add D
  have he : deriv (rim n D) = fun y => (↑n+2)*(D+y^2)^(n+1)*(2*y) := by
    funext y
    convert! ((dh y).pow (n+2)).deriv using 1
    simp only [Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega]
  rw [he]
  have ht := ((((dh x).pow (n+1)).const_mul ((n:ℝ)+2)).mul ((hasDerivAt_id' x).const_mul 2)).deriv
  convert! ht using 1
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
  ring

def cost (n : ℕ) : ℝ := 2*(n+2)+4*(n+2)*(n+1)

lemma rim_lap {a D : ℝ} {n : ℕ} (ha : 0 < a) (hd : 2 ≤ D) (hc : cost n ≤ a*D)
    (x : ℝ) : deriv (deriv (rim n D)) x ≤ a * rim n D x := by
  have hD : 0 < D := by linarith
  have hx : 0 < D+x^2 := by positivity
  rw [rim_second,rim]
  calc
    _ ≤ cost n * (D+x^2)^(n+1) := by
      rw [cost,add_mul]
      refine add_le_add le_rfl ?_
      rw [pow_succ' (D+x^2) n,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD.le) (by positivity)) (by positivity)
    _ ≤ a * (D+x^2)^(n+2) := by
      rw [pow_succ _ (n+1),mul_comm _ (D+x^2),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hc.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) ha.le))
        (by positivity)

end Tangential.Wall.Jet
