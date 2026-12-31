module
public import Proofs.MomentFlux.Equation

/-! Integrated bounds for differences of periodic ODE solutions and their moving samples. -/
@[expose] public noncomputable section
namespace Tangential.MomentFlux
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open MomentSize TubeMoment
open scoped RealInnerProductSpace

variable {h T t s C : ℝ} {m l d p q r : Line} {M L D : ℕ → Line} {Y : ℕ → ℝ}


lemma sub_der (hm : Scalar T m) (hp : Scalar T p) :
    deriv (m-p) = deriv m - deriv p := by
  funext t
  exact ((hm.smooth.differentiable (by simp) t).hasDerivAt.sub
    (hp.smooth.differentiable (by simp) t).hasDerivAt).deriv

structure Track (T h : ℝ) (M L D : ℕ → Line) (m l d : Line) : Prop where
  period : 0 < T
  pos : 0 < h
  base : Converges T M m
  speed : Converges T L l
  source : Converges T D d
  terms : ∀ i, ODE h (M i) (L i) (D i)
  limit : ODE h m l d

namespace Track
variable (k : Track T h M L D m l d)
include k

lemma sub (i : ℕ) : ODE h (M i - m) (L i - l) (D i - d) := by
  intro t
  rw [sub_der (k.base.terms i) k.base.limit,sub_der (k.base.terms i).der k.base.limit.der,
    sub_der (k.speed.terms i) k.speed.limit]
  simp only [Pi.sub_apply]
  linarith only [k.terms i t,k.limit t]

lemma error :
    Tendsto (fun i => amount T (D i-d) + |h| * amount T (L i-l) / T) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_div,add_zero] using
    k.source.small.add ((k.speed.small.const_mul |h|).div_const T)

lemma slope : Tendsto (fun i => amount T (deriv (M i-m))) atTop (𝓝 0) := by
  have he := ((k.error.const_mul T).add (k.speed.small.const_mul |h|)).div_const (h^2)
  simp only [mul_zero,add_zero,zero_div] at he
  exact squeeze_zero (fun _ => amount_nonneg _ _) (fun i =>
    slope_bound ((k.base.terms i).sub k.base.limit) ((k.speed.terms i).sub k.speed.limit)
      (k.sub i) k.period k.pos) he

lemma samples (hY : ∀ i, Y i ∈ Icc 0 T) :
    Tendsto (fun i => M i (Y i) - m (Y i)) atTop (𝓝 0) := by
  have he := k.slope.add (k.base.small.div_const T)
  simp only [zero_div,add_zero] at he
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) he
  exact (bound k.period ((k.base.terms i).sub k.base.limit) (hY i)).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (abs_integral_le_integral_abs ..) k.period.le))

lemma flux_samples (hY : ∀ i, Y i ∈ Icc 0 T) :
    Tendsto (fun i => flux h (M i-m) (L i-l) (Y i)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i =>
    flux_bound ((k.base.terms i).sub k.base.limit) ((k.speed.terms i).sub k.speed.limit)
      (k.sub i) k.period (hY i)) k.error

end Track

end Tangential.MomentFlux
