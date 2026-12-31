module
public import Proofs.GrowingODE.Dichotomy

/-! Smooth normalized line tests and their inner products. -/
@[expose] public noncomputable section
namespace Tangential.GrowingLine
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingAxis GrowingWeak GrowingODE

variable {c : Cells} {V f g : Line} {a : ℝ}

def fieldV (c : Cells) (V : Line) : Line := fun s => 2 * scaled c V s

lemma cont (hc : MatchedLine V) (c : Cells) : Continuous (fieldV c V) := by
  have h := hc.1.continuous
  exact continuous_const.mul ((h.comp (continuous_id'.div_const _)).div_const _)

lemma smooth {c : Cells} (hV : MatchedLine V) (hf : LineMode V a f) :
    ContDiff ℝ ∞ (axis c f) := by
  have hd := hf.smooth hV
  exact (hd.comp (contDiff_id.div_const _)).div_const _

lemma normal_mode (hc : c.Lines) (hV : MatchedLine V) (hu : Confines V)
    (hf : LineMode V a f) : Mode (fieldV c V) (axis c f) (a/c.v₀) := by
  let b := (√(√c.v₀))⁻¹
  let q := GrowingAxis.stretch c.unitScale f
  have hh := redo hc hf
  have hq : ContDiff ℝ ∞ q := (hf.smooth hV).comp (contDiff_const.mul contDiff_id)
  have hd : deriv (axis c f) = b • deriv q := by
    rw [axis_eq]
    ext t
    exact ((hq.differentiable (by simp) t).hasDerivAt.const_mul b).deriv
  have hd' : deriv (deriv (axis c f)) = b • deriv (deriv q) := by
    rw [hd]
    ext t
    exact (((show ContDiff ℝ ∞ (deriv q) from hq.deriv').differentiable (by simp) t).hasDerivAt.const_mul b).deriv
  have hd2 : MemLp (deriv (deriv (axis c f))) 2 := by
    have he : deriv (deriv q) = fun t => deriv (deriv f) (c.unitScale*t) * c.unitScale^2 :=
      funext (scale_second hf.1 _)
    rw [hd',he]
    exact ((scale_l2 hc.unitScale_pos
      ((hf.second_decay hu hV).1.comp (continuous_id'.prodMk (continuous_const (y:=(0:ℝ)))))
      (Crest.l2 (hf.second_decay hu hV))).mul_const _).const_smul _
  have h0 : ∀ s, -deriv (deriv (axis c f)) s + fieldV c V s * axis c f s = a/c.v₀ * axis c f s := by
    intro s
    rw [hd',axis_eq,fieldV]
    change -(b * deriv (deriv q) s) + 2*scaled c V s * (b*q s) = a/c.v₀*(b*q s)
    have he : -deriv (deriv q) s + 2 * scaled c V s * q s = a/c.v₀ * q s := hh.2.2.2 s
    linear_combination b * he
  refine ⟨⟨smooth hV hf,axis_l2 hc hf,?_,?_⟩,hd2,h0⟩
  · rw [hd]
    unfold q
    rw [scale_deriv (hf.1.differentiable (by decide))]
    exact ((scale_l2 hc.unitScale_pos (hf.1.continuous_deriv (by decide))
      (Crest.l2 (hf.first_decay hu hV))).mul_const _).const_smul _
  have he : fieldV c V * axis c f = (a/c.v₀) • axis c f + deriv (deriv (axis c f)) := by
    ext t
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [h0 t]
  rw [he]
  exact ((axis_l2 hc hf).const_smul _).add hd2

lemma coeff_scale (hc : c.Lines) (g f : Line) :
    coeff (axis c g) (axis c f) = coeff g f := by
  have hr := hc.unitScale_pos
  have h (s : ℝ) : axis c f s * axis c g s =
      c.unitScale * (f (c.unitScale*s) * g (c.unitScale*s)) := by
    rw [axis_eq,axis_eq]
    simp only [Pi.smul_apply,smul_eq_mul,GrowingAxis.stretch]
    rw [mul_mul_mul_comm,← sq,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
    rfl
  have he := Measure.integral_comp_mul_left (fun t => f t * g t) c.unitScale
  simp only [coeff,h,integral_const_mul,he,smul_eq_mul,abs_of_pos (inv_pos.mpr hr)]
  exact mul_inv_cancel_left₀ hr.ne' _

end Tangential.GrowingLine

