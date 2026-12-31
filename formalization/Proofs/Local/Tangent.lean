module
public import Proofs.Local.Forced

/-! Differentiate in signed amplitude before selecting a physical speed.
The derivative of the squared speed factors out one power of amplitude. -/
@[expose] public noncomputable section
namespace Tangential.Galerkin.Frame
open Filter
open scoped Topology RealInnerProductSpace
variable {c : Cells} {b : Frame c c.LStar} {g : ℝ → H c.LStar} {d : Line} {γ : ℝ}

def drift (c : Cells) (d : Line) (a : ℝ) := d (a^2) / c.a
def fall (c : Cells) (d : Line) (a : ℝ) := -(2*drift c d a + a * deriv (drift c d) a)

lemma speed_shift {k a : ℝ} (hc : c.Lines) (he : k^2 = c.a+a^2*d (a^2)) :
    (k/c.kStar)^2-1 = a^2 * drift c d a := by
  rw [div_pow,he,hc.kStar_sq,drift]
  field_simp [hc.a_pos.ne']
  ring

variable (h : b.Law g d γ)
include h

lemma Law.drift_analytic : AnalyticAt ℝ (drift c d) 0 := by
  have hd : AnalyticAt ℝ d ((0:ℝ)^2) := by simpa using h.analytic
  exact (hd.comp (f:=fun a => a^2) (by fun_prop)).div_const

lemma Law.fall_positive : AnalyticAt ℝ (fall c d) 0 ∧ 0 < fall c d 0 := by
  refine ⟨((analyticAt_const.mul h.drift_analytic).add
    (analyticAt_id.mul h.drift_analytic.deriv)).neg,?_⟩
  simp only [fall,drift,zero_pow (by decide : 2 ≠ 0),h.value,zero_mul,add_zero,neg_pos]
  exact mul_neg_of_pos_of_neg zero_lt_two (div_neg_of_neg_of_pos (neg_neg_of_pos h.pos) b.lines.a_pos)

lemma Law.speed_derivative : ∀ᶠ a in 𝓝 (0:ℝ),
    HasDerivAt (fun x => x^2 * drift c d x) (-(a * fall c d a)) a := by
  filter_upwards [h.drift_analytic.eventually_analyticAt] with a ha
  have hd : HasDerivAt (fun x : ℝ => x^2) (2*a) a := by
    simpa using! (hasDerivAt_id' a).pow 2
  convert hd.fun_mul ha.differentiableAt.hasDerivAt using 1
  unfold fall
  ring

variable (hg : b.Branch g)
include hg

lemma Branch.signed_equation : ∀ᶠ a in 𝓝 (0:ℝ),
    b.signedPoint g a + (a^2*drift c d a) • b.angularOp (b.signedPoint g a) =
      b.prod (b.signedPoint g a) (b.signedPoint g a) := by
  have hv : ContinuousAt (fun a : ℝ => 1+a^2*drift c d a) 0 :=
    continuousAt_const.add ((continuousAt_id.pow 2).mul h.drift_analytic.continuousAt)
  have hp := hv.eventually (lt_mem_nhds (show (0:ℝ) < 1 + 0^2*drift c d 0 by simp))
  filter_upwards [hp,h.data,(normalized_limit c).eventually hg.solve] with a ha hd hs
  have he : a^2*drift c d a = c.normalizer*a*b.tune (g (c.normalizer*a)) := by
    have hh : c.a*c.normalizer*b.tune (g (c.normalizer*a)) = a*d (a^2) := hd
    rw [drift,mul_div_assoc',div_eq_iff b.lines.a_pos.ne']
    linarith only [congrArg (a * ·) hh]
  have hx := sub_eq_zero.mp (hs _ ((Real.sq_sqrt ha.le).trans (congrArg (1+·) he)))
  rw [principal_apply,Real.sq_sqrt ha.le,add_sub_cancel_left] at hx
  exact hx

lemma Branch.tangent :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ r : ℝ, r^2-1 = a^2*drift c d a →
      let x := b.signedPoint g a
      let y := deriv (b.signedPoint g) a
      b.principal r y = (2:ℝ) • b.prod x y + (a*fall c d a) • b.angularOp x := by
  filter_upwards [h.speed_derivative,hg.point_analytic.eventually_analyticAt,
    (hg.signed_equation h).eventually_nhds] with a hd ha he r hr
  have hx := ha.differentiableAt.hasDerivAt
  have hl := hx.fun_add (hd.fun_smul (b.angularOp.hasFDerivAt.comp_hasDerivAt a hx))
  have hp := (b.prod.hasFDerivAt.comp_hasDerivAt a hx).clm_apply hx
  have hh := (hl.congr_of_eventuallyEq (EventuallyEq.symm he)).unique hp
  simp only [Function.comp_apply,b.prod_comm (deriv (b.signedPoint g) a)] at hh
  dsimp only
  rw [principal_apply,hr]
  rw [neg_smul,← add_assoc,← sub_eq_add_neg,sub_eq_iff_eq_add,← two_smul ℝ] at hh
  exact hh

omit h in
lemma Branch.tangent_zero :
    deriv (b.signedPoint g) 0 = c.normalizer • b.tone 1 := by
  have hu : HasDerivAt (fun x => c.normalizer*x) c.normalizer 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul c.normalizer
  have hd : AnalyticAt ℝ (fun a => g (c.normalizer*a)) 0 :=
    (show AnalyticAt ℝ g (c.normalizer*0) by simpa using hg.analytic).comp
      (f:=fun a => c.normalizer*a) (analyticAt_const.mul analyticAt_id)
  have hv := hu.fun_smul hd.differentiableAt.hasDerivAt
  have hh := (hv.const_add b.linePoint).deriv
  simpa only [mul_zero,hg.value,zero_smul,zero_add] using! hh

end Tangential.Galerkin.Frame
