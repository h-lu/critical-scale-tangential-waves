module
public import Proofs.Kernel.Embedding
public import Proofs.Rigidity.Pulse

/-! Pointwise boundedness and rescaling of a classical L² kernel field. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory StripTrace
open scoped ContDiff
variable {t : Option ℝ} {U W v f : Field} {c : Cells} {B : ℝ}

lemma mixed_bound (hf : ContDiff ℝ 2 f) (ha : Allowed t f)
    (h : L2Cell t f) (hx : L2Cell t (dx f)) (hy : L2Cell t (dy f))
    (hm : L2Cell t (dx (dy f))) (p : Pt) :
    |f p|^2 ≤ cap t (f*f) + cap t (dx (f*f)) := by
  have h1 := hf.differentiable (by decide)
  have h2 := diff_dx hf
  rw [sq,← abs_mul]
  apply bound (f := f*f) (hf.mul hf) (ha.mul ha) (h.integrable_mul h) _ _ _ p
  · rw [dx_mul h1 h1]
    exact (hx.integrable_mul h).add (h.integrable_mul hx)
  · rw [dy_mul h1 h1]
    exact (hy.integrable_mul h).add (h.integrable_mul hy)
  rw [dx_mul h1 h1,dy_add (h2.mul h1) (h1.mul h2),dy_mul h2 h1,dy_mul h1 h2,← commute hf]
  exact ((hm.integrable_mul h).add (hx.integrable_mul hy)).add
    ((hy.integrable_mul hx).add (h.integrable_mul hm))

lemma CellKernel.bounded (hv : CellKernel t U v) (hu : ContDiff ℝ ∞ U)
    (hb : ∀ x, -B ≤ U x) (hd : BoundedField (dy U)) : BoundedField v := by
  obtain ⟨hx,hy⟩ := hv.gradient hb
  have hm := (hv.mixed hu hb hd).1
  refine ⟨cap t (v*v) + cap t (dx (v*v)) + 1,fun p _ => ?_⟩
  nlinarith only [mixed_bound hv.1 hv.2.1 hv.2.2.1 hx hy hm p,sq_nonneg (|v p|-1/2)]

namespace Cells.Lines
variable (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : CellKernel t (c.U W) v)
include hc hw hv

lemma kernel_bounded : BoundedField v := by
  obtain ⟨A,hA⟩ := hw.2.1
  have hf := hw.smooth hc.isUpper
  have hu := contDiff_line hc.isUpper.smooth
  apply hv.bounded (hu.sub hf) (B := A)
  · intro x
    simp only [U,Pi.sub_apply,liftLine]
    linarith only [hc.isUpper.pos x.1,(abs_le.mp (hA x trivial)).2]
  rw [U,dy_sub (hu.differentiable (by simp)) (hf.differentiable (by simp)),dy_line,zero_sub]
  obtain ⟨C,hC⟩ := (show NormalDecay (dy W) from NormalDecay.of_higher (hw.higher hc.isUpper 1).2.2).bounded
  exact ⟨C,fun x _ => by simpa using hC x trivial⟩

lemma kernel_field : c.DifferenceField (c.normalized W) (c.normalized W) 0 (c.normalized v) := by
  rw [normalize_eq,normalize_eq]
  obtain ⟨A,hA⟩ := (hc.kernel_bounded hw hv).rescale c.v₀⁻¹ c.unitScale
  refine ⟨(smooth_dilate hv.1 c.unitScale).const_smul c.v₀⁻¹,fun x => ?_,|A|+1,by positivity,fun x => ?_⟩
  · rw [lap_smul,lap_dilate hv.1,hc.unitScale_sq,V_scale]
    simp only [Pi.smul_apply,smul_eq_mul,dilate,scaleLine]
    have he := hv.2.2.2 (c.unitScale*x.1,c.unitScale*x.2)
    simp only [U,Pi.sub_apply,liftLine] at he
    linear_combination c.v₀⁻¹^2 * he
  simp only [zero_mul,Real.exp_zero,mul_one]
  exact (hA x trivial).trans ((le_abs_self A).trans (lt_add_one _).le)

end Cells.Lines
end Tangential

