module
public import Proofs.NeumannGap.Pairing

/-! Green's formula with a bounded test function that can have a nonzero limit. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

def ratio (U k T : Line) (l : ℝ) : Line :=
  fun s => -residual U T s / k s + l * (T s / k s)

structure Dilation (U k T : Line) : Prop where
  diff : Differentiable ℝ T
  d2 : Differentiable ℝ (deriv T)
  d0 : deriv T 0 = 0
  bound : ∃ M, ∀ s, |T s| ≤ M
  slope : ∃ M, ∀ s, |deriv T s| ≤ M
  int : Integrable (fun s => k s * T s)
  mean : 0 ≤ ∫ s in ray, k s * T s
  cont : ∀ l, Continuous (ratio U k T l)
  inc : ∀ l, l ≤ 0 → StrictMonoOn (ratio U k T l) (Ici 0)

variable {U k T f g : Line} {l a : ℝ}

lemma bounded_product (hf : MemLp f 2) (hg : Continuous g) (hb : ∃ M, ∀ s, |g s| ≤ M) :
    MemLp (fun s => f s * g s) 2 := by
  obtain ⟨M,hM⟩ := hb
  apply (hf.mul_const M).mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  refine Eventually.of_forall fun s => ?_
  simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM s).trans (le_abs_self _)) (abs_nonneg _)

lemma Dilation.wr_square (h : Dilation U k T) (hf : Regular f) :
    Integrable (fun s => wr f T s ^ 2) := by
  have hi := bounded_product hf.size.der h.diff.continuous h.bound
  have hj := bounded_product hf.size.mass h.d2.continuous h.slope
  exact (hi.sub hj).integrable_sq

namespace Obstruction
variable (h : Obstruction U k f l a)
include h

lemma green (hd : Dilation U k T) (hk : Regular k) (hp : ∀ s, 0 < k s) (c t : ℝ) :
    (∫ s in (0:ℝ)..t, excess f k (ratio U k T l) c s) =
      -wr f T t - (a * (∫ s in (0:ℝ)..t, k s * T s) + c * ∫ s in (0:ℝ)..t, k s * f s) := by
  let g := excess f k (ratio U k T l) c
  have hg : Continuous g := (hk.diff.continuous.mul h.reg.diff.continuous).mul
    ((hd.cont l).sub continuous_const)
  have h₁ : Continuous (fun s => k s * T s) := hk.diff.continuous.mul hd.diff.continuous
  have h₂ : Continuous (fun s => k s * f s) := hk.diff.continuous.mul h.reg.diff.continuous
  have hb (s : ℝ) : HasDerivAt (wr f T)
      (-g s - (a * (k s * T s) + c * (k s * f s))) s := by
    refine (wr_deriv (h.reg.diff _) (hd.diff _) (h.reg.d2 _).hasDerivAt
      (hd.d2 _).hasDerivAt).congr_deriv ?_
    rw [h.ode]
    unfold g excess ratio residual
    have hn := (hp s).ne'
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hb s)
    ((hg.neg.sub ((continuous_const.mul h₁).add (continuous_const.mul h₂))).intervalIntegrable
      (μ:=volume) 0 t)
  have ha := (h₁.intervalIntegrable (μ:=volume) 0 t).const_mul a
  have hc := (h₂.intervalIntegrable (μ:=volume) 0 t).const_mul c
  have hz : wr f T 0 = 0 := by rw [wr,h.reg.d0,hd.d0,zero_mul,mul_zero,sub_zero]
  rw [intervalIntegral.integral_sub (f:=fun s => -g s) (hg.neg.intervalIntegrable _ _) (ha.add hc),
    intervalIntegral.integral_neg,intervalIntegral.integral_add ha hc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hz,sub_zero] at hi
  unfold g at hi
  linarith only [hi]

end Obstruction

end Tangential.NeumannGap

