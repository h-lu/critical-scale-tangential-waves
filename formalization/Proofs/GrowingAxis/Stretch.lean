module
public import Proofs.Crest.Form
public import Proofs.Direction.Line
public import Proofs.TrialWeak.Tests

/-! Normal spectral parameters under a change of units. -/
@[expose] public noncomputable section
namespace Tangential.GrowingAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation LineForm
open scoped RealInnerProductSpace

variable {c : Cells} {V f : Line} {a r : ℝ}

def stretch (r : ℝ) (f : Line) : Line := fun t => f (r*t)

lemma scale_deriv (hf : Differentiable ℝ f) (r : ℝ) :
    deriv (stretch r f) = fun t => deriv f (r*t) * r := by
  ext t
  exact ((hf _).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul r)).deriv.trans
    (by simp [mul_one])

lemma scale_second (hf : ContDiff ℝ 2 f) (r t : ℝ) :
    deriv (deriv (stretch r f)) t = deriv (deriv f) (r*t) * r^2 := by
  have h := scale_deriv (hf.differentiable (by decide)) r
  have h1 := scale_deriv (hf.differentiable_deriv_two) r
  rw [h]
  change deriv (fun x => stretch r (deriv f) x * r) t = _
  have hd : DifferentiableAt ℝ (stretch r (deriv f)) t :=
    (hf.differentiable_deriv_two.comp ((differentiable_const r).mul differentiable_id)) t
  rw [(hd.hasDerivAt.mul_const r).deriv,h1]
  ring

lemma scale_l2 (hr : 0 < r) (hf : Continuous f) (hi : MemLp f 2) :
    MemLp (stretch r f) 2 :=
  (memLp_two_iff_integrable_sq (hf.comp (continuous_const.mul continuous_id')
    ).aestronglyMeasurable).mpr
    ((integrable_comp_mul_left_iff _ hr.ne').mpr hi.integrable_sq)

lemma scale_mass (hr : 0 < r) (hf : 0 < ∫ t, f t ^ 2) :
    0 < ∫ t, stretch r f t ^ 2 := by
  have h := Measure.integral_comp_mul_left (fun t => f t^2) r
  unfold stretch
  rw [h,smul_eq_mul,abs_of_pos (inv_pos.mpr hr)]
  exact mul_pos (inv_pos.mpr hr) hf

def scaled (c : Cells) (V : Line) : Line := fun t => V (t/√c.v₀)/c.v₀

lemma undo (hc : c.Lines) (h : LineMode (scaled c V) a f) :
    LineMode V (c.v₀*a) (stretch (√c.v₀) f) := by
  have hr := Real.sqrt_pos.mpr hc.v₀_pos
  refine ⟨h.1.comp (contDiff_const.mul contDiff_id),scale_l2 hr h.1.continuous h.2.1,
    scale_mass hr h.2.2.1,fun t => ?_⟩
  have he := h.2.2.2 (√c.v₀*t)
  rw [scaled,mul_div_cancel_left₀ _ hr.ne'] at he
  rw [scale_second h.1,Real.sq_sqrt hc.v₀_pos.le,stretch]
  field_simp [hc.v₀_pos.ne'] at he
  linarith only [he]

lemma redo (hc : c.Lines) (h : LineMode V a f) :
    LineMode (scaled c V) (a/c.v₀) (stretch c.unitScale f) := by
  have hr := hc.unitScale_pos
  refine ⟨h.1.comp (contDiff_const.mul contDiff_id),scale_l2 hr h.1.continuous h.2.1,
    scale_mass hr h.2.2.1,fun t => ?_⟩
  have he := h.2.2.2 (c.unitScale*t)
  rw [scale_second h.1,scaled,stretch,show t / √c.v₀ = c.unitScale*t by
    simp [Cells.unitScale,div_eq_mul_inv,mul_comm],
    show c.unitScale^2 = c.v₀⁻¹ by rw [Cells.unitScale,inv_pow,Real.sq_sqrt hc.v₀_pos.le]]
  field_simp [hc.v₀_pos.ne']
  linarith only [he]

end Tangential.GrowingAxis

