module
public import Proofs.TailAxis.Law

/-! The two exponential invariants exclude every higher mode and identify the normalized limit. -/
@[expose] public noncomputable section
namespace Tangential.TailAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation AxisLimit Rates

variable {c : Cells} {f g : Field} {μ d : ℝ}

def shape (μ d : ℝ) : Line := fun z =>
  (exp (-μ*z)*(μ-d) + exp (μ*z)*(μ+d))/(2*μ)

lemma shape_smooth (μ d : ℝ) : ContDiff ℝ ∞ (shape μ d) := by
  unfold shape
  fun_prop

lemma shape_der (μ d : ℝ) :
    deriv (shape μ d) = fun z => (exp (-μ*z)*(-μ)*(μ-d) + exp (μ*z)*μ*(μ+d))/(2*μ) := by
  ext z
  unfold shape
  simpa only [Pi.add_apply,mul_one] using (((((hasDerivAt_id' z).const_mul (-μ)).exp.mul_const (μ-d)).add
    (((hasDerivAt_id' z).const_mul μ).exp.mul_const (μ+d))).div_const (2*μ)).deriv

lemma shape_simple (hμ : 0 < μ) (d : ℝ) : deriv (deriv (shape μ d)) 0 ≠ 0 := by
  rw [shape_der]
  have he := ((((((hasDerivAt_id' (0:ℝ)).const_mul (-μ)).exp.mul_const (-μ)).mul_const (μ-d)).add
    ((((hasDerivAt_id' (0:ℝ)).const_mul μ).exp.mul_const μ).mul_const (μ+d))).div_const (2*μ)).deriv
  simp only [Pi.add_apply,mul_one] at he
  rw [he]
  simp only [mul_zero,exp_zero,one_mul]
  rw [show -μ * -μ * (μ-d) + μ*μ*(μ+d) = 2*μ^3 by ring]
  positivity

lemma Law.invert (h : Law c f g) {ν : ℝ} {φ : Line}
    (hφ : LineMode c.upper (ν^2) φ) (z : ℝ) :
    ν * Tail.proj φ f z - Tail.proj φ g z =
      exp (-ν*z)*(ν*Tail.proj φ f 0 - Tail.proj φ g 0) := by
  have he := h.inv hφ z
  rw [energy,energy,mul_zero,exp_zero,one_mul] at he
  rw [← he,← mul_assoc,← exp_add,show -ν*z+ν*z = 0 by ring,exp_zero,one_mul]

lemma Law.ground (hc : c.Lines) (h : Law c f g) (z : ℝ) :
    P c f z = shape c.μ (P c g 0) z := by
  have h1 := h.invert hc.upper_mode.1 z
  have h2 := h.invert (ν:=-c.μ) (φ:=c.φplus) (by rw [neg_sq]; exact hc.upper_mode.1) z
  change c.μ * P c f z - P c g z = _ at h1
  have hz : Tail.proj c.φplus f 0 = 1 := h.value
  simp only [hz,mul_one,neg_neg] at h1 h2
  unfold shape P
  rw [eq_div_iff (by have := hc.mu_pos; positivity)]
  unfold P at h1
  linear_combination h1 - h2

lemma Law.higher (hc : c.Lines) (h : Law c f g) (z : ℝ) (ν : ℝ) (φ : Line)
    (hn : c.μ < ν) (hm : LineMode c.upper (ν^2) φ) : Tail.proj φ f z = 0 := by
  have hi := Tail.mode_int hc hm
  have h1 := decay h hi (-1) (by simp) (ν:=ν) (by linarith) (h.inv hm) z
  have h2 := decay h hi 1 (by simp) (ν:=-ν) (by linarith)
    (h.inv (φ:=φ) (ν:=-ν) (by rw [neg_sq]; exact hm)) z
  apply (mul_eq_zero.mp (show 2*ν*Tail.proj φ f z = 0 by linarith only [h1,h2])).resolve_left
  have := hc.mu_pos
  linarith

theorem identify (hc : c.Lines) (h : Law c f g) {F : ℕ → Field}
    (hf : Limit c.μ F f) (s z : ℝ) : f (s,z) = shape c.μ (P c g 0) z * c.φplus s := by
  obtain ⟨hd,hi⟩ := hf.section z
  exact congrFun (Tail.total hc hd hi (h.ground hc z) (h.higher hc z)) s

end Tangential.TailAxis

