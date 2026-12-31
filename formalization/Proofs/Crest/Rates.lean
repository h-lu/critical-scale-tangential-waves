module
public import Proofs.Crest.Law

/-! The four decreasing ratios, their order and the exact pointwise identity. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

lemma rate_cont {f : Line} (hf : EvenSmooth f) (hp : ∀ s, 0 < f s) :
    Continuous (rate f) := hf.gamma.smooth.continuous.div hf.smooth.continuous (fun s => (hp s).ne')

lemma rate_mul {f : Line} {s : ℝ} (hp : 0 < f s) : rate f s * f s = Gamma f s :=
  div_mul_cancel₀ _ hp.ne'

lemma rate_deriv {f : Line} (hf : EvenSmooth f) {s : ℝ} (hp : 0 < f s) :
    HasDerivAt (rate f) ((-s*Gamma (Gamma f) s*f s + s*(Gamma f s)^2)/(f s)^2) s := by
  exact ((hf.gamma.derivative s).div (hf.derivative s) hp.ne').congr_deriv (by ring)

lemma anti_deriv {f : Line} {s : ℝ} (hf : AntitoneOn f (Ici 0)) (hs : 0 ≤ s)
    {a : ℝ} (hd : HasDerivAt f a s) : a ≤ 0 :=
  hd.hasDerivWithinAt.nonpos_of_antitoneOn (uniqueDiffOn_Ici 0 s hs).accPt hf

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma k_ge_pos {s : ℝ} (hs : 0 < s) : rate f s ≤ rate k s := by
  have ht := anti_deriv h.ratio hs.le ((h.kc.derivative s).div (h.fc.derivative s) (h.fp s).ne')
  rw [div_le_iff₀ (sq_pos_of_pos (h.fp s)),zero_mul] at ht
  apply (div_le_div_iff₀ (h.fp s) (h.kp s)).mpr
  apply le_of_mul_le_mul_left _ hs
  linarith only [ht]

lemma k_ge {s : ℝ} (hs : 0 ≤ s) : rate f s ≤ rate k s := by
  rcases hs.eq_or_lt with rfl|hs
  · exact le_of_tendsto_of_tendsto ((rate_cont h.fc h.fp).continuousWithinAt (s:=Ioi 0) (x:=0))
      ((rate_cont h.kc h.kp).continuousWithinAt (s:=Ioi 0) (x:=0))
      (eventually_mem_nhdsWithin.mono fun _ hx => h.k_ge_pos hx)
  exact h.k_ge_pos hs

lemma ratio_le (s : ℝ) : k s/f s ≤ rate f s :=
  div_le_div_of_nonneg_right (h.gap s) (h.fp s).le

lemma product_le (s : ℝ) : rate k s * (k s/f s) ≤ rate f s * rate (Gamma f) s := by
  rw [← mul_div_assoc,rate_mul (h.kp s),mul_comm (rate f s),rate,Pi.div_apply,
    rate,Pi.div_apply]
  have hp := h.gp s
  have hf := h.fp s
  field_simp
  exact h.dom s

lemma identity (s : ℝ) :
    f s = c.V s + rate f s + k s/f s - s^2*rate f s*rate (Gamma f) s := by
  apply mul_right_cancel₀ (h.fp s).ne'
  rw [sub_mul,add_mul,add_mul,div_mul_cancel₀ _ (h.fp s).ne',rate_mul (h.fp s),
    show s^2*rate f s*rate (Gamma f) s*f s = s^2*(rate (Gamma f) s*(rate f s*f s)) by ring,
    rate_mul (h.fp s),rate_mul (h.gp s)]
  linarith only [h.ode s,h.fc.second s]

lemma origin : f 0 = 1 + rate f 0 + k 0/f 0 := by
  simpa only [h.lines.V_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using h.identity 0

lemma quadratic (s : ℝ) : f s ≤ c.V s + 2*rate f s - s^2*rate f s ^ 2 := by
  have hu := mul_le_mul_of_nonneg_left (h.rate_le s) (mul_nonneg (sq_nonneg s) (h.fp_rate s).le)
  linarith only [h.identity s,h.ratio_le s,hu]

end Law
end Tangential.Crest
