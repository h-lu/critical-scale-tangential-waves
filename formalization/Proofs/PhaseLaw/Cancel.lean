module
public import Proofs.PhaseLaw.Derivatives

/-! Exact cancellations of the normal and potential terms against the angular derivative. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

lemma mean_left {U : Set Point} (ht : Stable U) (he : EqOn u v U) (hp : p ∈ U) (w : Data) :
    mean u w p = mean v w p := by rw [mean,mean,wave_congr ht he hp]

lemma mean_right {U : Set Point} (ht : Stable U) (he : EqOn u v U) (hp : p ∈ U) (w : Data) :
    mean w u p = mean w v p := by rw [mean,mean,wave_congr ht he hp]

lemma shuffle (u v w : Data) (p : Point) : mean (u*v) w p = mean v (u*w) p := by
  rw [mul_comm u v,mean_mul]

lemma weighted (ha : Coeff g c a) (hu : Regular g c u) (hp : p ∈ band g c) :
    mean (a*u) (theta u) p = 0 := by
  have ht := stable g c
  have he := mean_angular ht hu.family (ha.times hu).family hp
  rw [mean_comm (theta u),mean_right ht (ha.angular hu) hp,← shuffle] at he
  linarith

lemma quadratic (hu : Regular g c u) (hp : p ∈ band g c) :
    mean (u*u) (theta u) p = 0 := by
  have ht := stable g c
  have he := mean_angular ht (hu.mul hu).family hu.family hp
  rw [mean_left ht (show EqOn (theta (u*u)) (theta u*u+u*theta u) (band g c) from
    fun _ hp => angular_product hu hu hp) hp,
    mean_add ht (hu.angular.mul hu).family (hu.mul hu.angular).family hu.family hp,
    mul_comm u (theta u),mean_mul,mean_comm (theta u)] at he
  linarith

lemma normal_zero (ha : Coeff g c a) (hu : Regular g c u) (hp : p ∈ band g c) :
    mean (dn (a * dn u)) (theta u) p = 0 := by
  have ht := stable g c
  have he := mean_normal ht (ha.times hu.normal).family hu.angular.family hp
  rw [mean_right ht (show EqOn (dn (theta u)) (theta (dn u)) (band g c) from
    fun _ hp => normal_theta hu hp) hp,weighted ha hu.normal hp,add_zero] at he
  exact he

lemma cubic (ha : Coeff g c a) (hu : Regular g c u) (hp : p ∈ band g c) :
    mean (a*(u*u)) (theta u) p = 0 := by
  have ht := stable g c
  have he := mean_angular ht (ha.times (hu.mul hu)).family hu.family hp
  have heq : EqOn (theta (a*(u*u))) (a*(theta u*u)+a*(u*theta u)) (band g c) := by
    intro q hq
    rw [ha.angular (hu.mul hu) hq,← mul_add,Pi.mul_apply,Pi.mul_apply,angular_product hu hu hq]
  rw [mean_left ht heq hp,mean_add ht (ha.times (hu.angular.mul hu)).family
    (ha.times (hu.mul hu.angular)).family hu.family hp,mul_comm u (theta u),
    shuffle a,mean_mul,mean_comm (theta u),mul_left_comm u a] at he
  linarith

def potential (B u : Data) := (2:ℝ) • (B*u) - u*u

lemma potential_regular (hB : Coeff g c B) (hu : Regular g c u) :
    Regular g c (potential B u) :=
  ((hB.times hu).smul 2).sub (hu.mul hu)

lemma potential_zero (ha : Coeff g c a) (hB : Coeff g c B) (hu : Regular g c u)
    (hp : p ∈ band g c) : mean (a*potential B u) (theta u) p = 0 := by
  rw [potential,mul_sub,mul_smul_comm,← mul_assoc,
    mean_sub (stable g c) (((ha.mul hB).times hu).smul 2).family
      (ha.times (hu.mul hu)).family hu.angular.family hp,mean_const,
    weighted (ha.mul hB) hu hp,cubic ha hu hp,mul_zero,sub_zero]

end Tangential.PhaseLaw
