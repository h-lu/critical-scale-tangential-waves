module
public import Proofs.PhaseLaw.Cancel

/-! A flux identity with independent momentum and both residuals retained. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

def drift (t : ℝ) (k : Point → ℝ) (u : Data) :=
  t • slowD u + scalar k*theta u

def gap (t : ℝ) (a : Data) (k : Point → ℝ) (u v : Data) :=
  a*v - drift t k u

def force (t : ℝ) (a B : Data) (k : Point → ℝ) (u v : Data) :=
  a*potential B u - dn (a*dn u) - drift t k v

def flux (u v : Data) := mean v (theta u)

lemma drift_reg (hk : Freq g c k) (hu : Regular g c u) (t : ℝ) :
    Regular g c (drift t k u) :=
  ((hu.next slow).smul t).add (hu.angular.scale hk)

lemma gap_reg (ha : Coeff g c a) (hk : Freq g c k) (hu : Regular g c u) (hv : Regular g c v)
    (t : ℝ) : Regular g c (gap t a k u v) :=
  (ha.times hv).sub (drift_reg hk hu t)

lemma force_reg (ha : Coeff g c a) (hB : Coeff g c B) (hk : Freq g c k)
    (hu : Regular g c u) (hv : Regular g c v) (t : ℝ) : Regular g c (force t a B k u v) :=
  ((ha.times (potential_regular hB hu)).sub (ha.times hu.normal).normal).sub (drift_reg hk hv t)

lemma flux_reg (hu : Regular g c u) (hv : Regular g c v) :
    Freq g c (flux u v) := Freq.mean hv hu.angular

lemma flux_deriv (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c) :
    fderiv ℝ (flux u v) p slow = mean (slowD v) (theta u) p +
      mean v (theta (slowD u)) p := by
  have ht := stable g c
  have he := mean_d ht hv.family hu.angular.family hp slow_covariant (fun _ _ => contDiffAt_const)
  have hh : EqOn (vary (fun _ => slow) (theta u)) (theta (slowD u)) (band g c) :=
    fun _ hq => slow_theta hu hq
  rw [mean_right ht hh hp] at he
  exact he

lemma drift_pair (hk : Freq g c k) (hu : Regular g c u) (hv : Regular g c v)
    (hp : p ∈ band g c) (t : ℝ) :
    mean (drift t k u) v p = t*mean (slowD u) v p + k p*mean (theta u) v p := by
  rw [drift,slowD,mean_add (stable g c) ((hu.next slow).smul t).family (hu.angular.scale hk).family
    hv.family hp,mean_const,PhaseOrbit.mean_scale (hk.inv p hp)]

theorem identity (ha : Coeff g c a) (hB : Coeff g c B) (hk : Freq g c k)
    (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c) (t : ℝ) :
    mean (force t a B k u v) (theta u) p + t*fderiv ℝ (flux u v) p slow =
      mean (theta v) (gap t a k u v) p := by
  have ht := stable g c
  have hw := ha.times (potential_regular hB hu)
  have hx := (ha.times hu.normal).normal
  rw [force,mean_sub ht (hw.sub hx).family (drift_reg hk hv t).family hu.angular.family hp,
    mean_sub ht hw.family hx.family hu.angular.family hp,potential_zero ha hB hu hp,
    normal_zero ha hu hp,drift_pair hk hv hu.angular hp,flux_deriv hu hv hp,
    mean_comm (theta v) (gap t a k u v),gap,mean_sub ht (ha.times hv).family (drift_reg hk hu t).family
      hv.angular.family hp,weighted ha hv hp,drift_pair hk hu hv.angular hp,
    mean_comm (theta u) (theta v),mean_comm (slowD u) (theta v)]
  have he := PhaseOrbit.mean_angular ht hv.family (hu.next slow).family hp
  change mean (theta v) (slowD u) p + mean v (theta (slowD u)) p = 0 at he
  linear_combination t * he

end Tangential.PhaseLaw
