module
public import Proofs.Tangent.Path

/-! Differentiation at fixed physical coordinate with period as
parameter. The normal derivative at the moving trough is prescribed. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter Galerkin MeasureTheory
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {H T : ℝ} {W v : Field}

namespace Tangent

structure Motion (c : Cells) (T : ℝ) (W v : Field) : Prop extends Flow c T W v (-1/T) where
  wave : Wave c.upper W T

def field (W v : Field) (T : ℝ) := physicalVariation W v (-1/T)

namespace Motion
variable (h : Motion c T W v) (hc : c.Lines)
include h

lemma dy_at (s : ℝ) :
    dy (field W v T) (s,T/2) = -dy (dy W) (s,T/2)/2 := by
  have ht := h.wave.2.1
  have hv := (h.even.shift_half h.core.period).dy_zero (h.core.rotate _).diff
  rw [dy_shift h.core.diff] at hv
  simp only [shift,zero_add] at hv
  have hd := diff_dy h.cell.1.1
  have hh : Differentiable ℝ (zMul (dy W)) := differentiable_snd.mul hd
  rw [field,physicalVariation,dy_add h.core.diff (hh.const_smul (-1/T)),dy_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,zMul.dy_eq hd,h.wave.dy_half,hv]
  field_simp
  ring

lemma at_half (s : ℝ) : field W v T (s,T/2) = v (s,T/2) := by
  simp [field,physicalVariation,zMul,h.wave.dy_half]

lemma chord_field (hc : c.Lines) : ChordField c T W W (field W v T) :=
  h.wave.jacobi_chord
    (h.wave.2.2.2.1.variation (h.cell.1.1.differentiable (by decide)) h.even _)
    (h.cell.variation hc h.period h.core h.eq)

end Motion

end Tangent

open Tangent in
lemma PeriodData.motion (h : PeriodData c F P) (hi : H ∈ Ioo 0 c.HStar) :
    ∃ v, Motion c (c.L H) (c.WH H) v ∧
      (∫ s, v (s,c.L H/2)*dy (dy (c.WH H)) (s,c.L H/2)) = (deriv c.L H)⁻¹ := by
  let u := c.invStress F H
  have hv := h.toValleyPath
  have hu : u ∈ Ioo 0 c.lineValue := hv.inv_mem hi
  obtain ⟨a,w,hw,hp,hs⟩ := hv.flow hu
  have hn := hv.period_regular hu
  have ht := (hv.solution u hu).least.1
  have hd := ((hv.analytic_period hu).differentiableAt.hasDerivAt.comp H (hv.inv_analytic hi).2).deriv
  change deriv (c.lengthH F P) H = deriv P u*(deriv (c.pathStress F) u)⁻¹ at hd
  rw [h.wh hi,h.length_eq,hd]
  change ∃ v, Motion c (P u) (shift (F u) (P u/2)) v ∧ _
  have hk : (deriv P u)⁻¹*a = -1/P u := by
    rw [inv_mul_eq_div,div_eq_div_iff hn ht.ne',hp]
    ring
  have hf := hw.flip.scale (deriv P u)⁻¹
  rw [hk] at hf
  refine ⟨_,⟨hf,hv.wave hu⟩,?_⟩
  change (∫ s, ((deriv P u)⁻¹ • shift w (P u/2)) (s,P u/2) *
    dy (dy (shift (F u) (P u/2))) (s,P u/2)) = _
  have h₁ (s : ℝ) : w (s,P u) = w (s,0) := by
    simpa only [shift,zero_add] using congrFun hw.core.period (s,0)
  have h₂ (s : ℝ) : dy (dy (F u)) (s,P u) = dy (dy (F u)) (s,0) := by
    have hh := hw.cell.core h.lines.isUpper hw.period
    simpa only [shift,zero_add] using congrFun hh.second.second.period (s,0)
  rw [dy_shift (hw.cell.1.1.differentiable (by decide)),dy_shift (diff_dy hw.cell.1.1)]
  simp only [Pi.smul_apply,smul_eq_mul,shift,add_halves,h₁,h₂,mul_assoc,integral_const_mul]
  rw [hs,mul_inv,inv_inv]

end Tangential
