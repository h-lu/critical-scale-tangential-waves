module
public import Proofs.GrowthWeight.Window

/-! Pass compact energy inequalities to a variable exponential weight. -/
@[expose] public noncomputable section
namespace Tangential.GrowthWeight
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak GrowingODE GrowingFlux Transverse LiftGap

variable {m r p : Line} {ν δ : ℝ}

structure Slope (ν : ℝ) (r p : Line) : Prop where
  reg : ContDiff ℝ ∞ p
  pos : ∀ z, 0 < p z
  bounded : ∃ B, ∀ z, |r z| ≤ B
  der : ∀ z, |deriv p z| ≤ r z * p z
  decay : ∃ d > 0, ν < d ∧ ∃ C > 0, ∀ z, p z ≤ C*exp (-d*|z|)

def Poincare (δ : ℝ) (r m : Line) :=
  ∀ q, compactLine q →
    δ * (∫ z, (q z*m z)^2) + (∫ z, (r z*q z*m z)^2) ≤ ∫ z, (deriv q z*m z)^2

lemma Slope.int (h : Slope ν r p) (hm : Continuous m) (hg : Growth ν m) :
    Integrable (fun z => (p z*m z)^2) := by
  obtain ⟨d,hd,hν,C,hC,hb⟩ := h.decay
  refine ((exp_mass hm hg hd hν).const_mul (C^2)).mono'
    ((h.reg.continuous.mul hm).pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← mul_assoc,mul_pow,mul_pow (C*_)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.pos z).le (hb z) 2) (sq_nonneg _)

lemma square_bound {f : Line} {B : ℝ} (hf : |f 0| ≤ B) : 0 ≤ B :=
  (abs_nonneg _).trans hf

lemma Slope.der_bound (h : Slope ν r p) {B : ℝ} (hb : ∀ z, |r z| ≤ B) (z : ℝ) :
    |deriv p z| ≤ B*p z :=
  (h.der z).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb z)) (h.pos z).le)

lemma sq_limit {f : ℕ → Line} {g : Line} {C : ℝ}
    (hf : ∀ n, Continuous (f n)) (hm : Continuous m)
    (hi : Integrable (fun z => (p z*m z)^2))
    (hb : ∀ n z, |f n z| ≤ C*p z) (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => ∫ z, (f n z*m z)^2) atTop (𝓝 (∫ z, (g z*m z)^2)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (((hf n).mul hm).pow 2).aestronglyMeasurable) (hi.const_mul (C^2)) (fun n =>
    Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ((hl z).mul_const _).pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← mul_assoc,mul_pow,mul_pow (C*_)]
  exact mul_le_mul_of_nonneg_right (by
    rw [← sq_abs (f n z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb n z) 2) (sq_nonneg _)

def cut (p : Line) (n : ℕ) : Line := cutoff n * p

lemma Slope.compact (h : Slope ν r p) (n : ℕ) : compactLine (cut p n) :=
  ⟨(cutoff_compact n).1.mul h.reg,(cutoff_compact n).2.mul_right⟩

lemma Slope.deriv_cut (h : Slope ν r p) (n : ℕ) (z : ℝ) :
    deriv (cut p n) z = deriv (cutoff n) z*p z + cutoff n z*deriv p z :=
  deriv_mul ((cutoff_compact n).1.differentiable (by simp) z)
    (h.reg.differentiable (by simp) z)

lemma Slope.pass (h : Slope ν r p) (hr : Continuous r) (hm : Continuous m)
    (hg : Growth ν m) (he : Poincare δ r m) :
    δ * (∫ z, (p z*m z)^2) + (∫ z, (r z*p z*m z)^2) ≤ ∫ z, (deriv p z*m z)^2 := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨C,hC⟩ := cutoff_lim.2.1
  obtain ⟨D,hD⟩ := cutoff_der_lim.2.1
  have hb := square_bound (f:=r) (hB 0)
  have hc := square_bound (f:=cutoff 0) (hC 0 0)
  have hi := h.int hm hg
  have hh (n z) : |cut p n z| ≤ C*p z := by
    rw [cut,Pi.mul_apply,abs_mul,abs_of_pos (h.pos _)]
    exact mul_le_mul_of_nonneg_right (hC n z) (h.pos z).le
  have hl (z) : Tendsto (fun n => cut p n z) atTop (𝓝 (p z)) := by
    simpa only [cut,Pi.mul_apply,one_mul] using (cutoff_lim.2.2 z).mul_const (p z)
  have h0 := sq_limit (fun n => (h.compact n).1.continuous) hm hi hh hl
  have h1 := sq_limit (f:=fun n z => r z*cut p n z) (g:=fun z => r z*p z)
    (C:=B*C) (fun n => hr.mul (h.compact n).1.continuous) hm hi (fun n z => by
      rw [abs_mul,mul_assoc]; exact mul_le_mul (hB z) (hh n z) (abs_nonneg _) hb)
      (fun z => (hl z).const_mul _)
  have h2 := sq_limit (f:=fun n => deriv (cut p n)) (g:=deriv p) (C:=D+C*B)
    (fun n => ((h.compact n).1.continuous_deriv (by simp))) hm hi (fun n z => by
      rw [h.deriv_cut]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (h.pos z),add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (hD n z) (h.pos z).le)
        (mul_le_mul (hC n z) (h.der_bound hB z) (abs_nonneg _) hc)) (fun z => by
      simp_rw [h.deriv_cut]
      simpa only [zero_mul,one_mul,zero_add] using
        ((cutoff_der_lim.2.2 z).mul_const (p z)).add ((cutoff_lim.2.2 z).mul_const (deriv p z)))
  exact le_of_tendsto_of_tendsto' ((h0.const_mul δ).add h1) h2 (fun n => he _ (h.compact n))

end Tangential.GrowthWeight

