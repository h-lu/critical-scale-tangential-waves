module
public import Proofs.Period.Distance

/-! Exclusion of a critical period in a trial neighborhood. Reflection
in the normal variable follows from the scalar-data theorem. -/
public noncomputable section
namespace Tangential
open Galerkin Set Data
variable {c : Cells} {F : ℝ → Field} {P : Line} {T H d : ℝ} {U W f : Field}

lemma Cells.Lines.bounded_even (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hf : SlowJacobi (c.U W) f) (hb : BoundedField f) : Data.Even f := by
  have hn := hc.normalized hw
  have bg : Background c (c.normalized W) (c.normalized W) := ⟨hc,hc.rank_bounds,hn,hn⟩
  have he := bg.even (hc.bounded_field hf hb)
  rw [← hc.unscale_normalized f]
  intro s z
  simp only [Cells.unscale,Pi.smul_apply,dilate,mul_neg,he _ _]

namespace PeriodLaw

lemma domain_of_jacobi (hc : c.Lines) (hw : PositiveCell c.upper W)
    (hf : Core T f) (he : EvenZ f) (hj : SlowJacobi (c.U W) f) : Domain c.upper T f :=
  ⟨hj.reg,hf.period,hf.l2,(hf.operator hc.isUpper).l2,
    hc.bounded_even hw hj hf.decay.bounded,he⟩

lemma jacobi_difference (hj : SlowJacobi (c.U W) f) (U : Field) :
    linearized c.upper U f = (2:ℝ) • ((W-U)*f) := by
  ext p
  have hh := hj.eq p
  simp only [linearized,A,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,Cells.U,liftLine] at hh ⊢
  linear_combination hh

lemma Gap.excludes (hg : Gap c.upper T U d) (hc : c.Lines) (hw : Wave c.upper W T)
    (hu : Domain c.upper T U) (hd : 0 < d) (he : Uniform univ (W-U) (d/4))
    (hf : Core T f) (ha : EvenZ f) (hj : SlowJacobi (c.U W) f) : f = 0 := by
  have hm := domain_of_jacobi hc hw.1 hf ha hj
  have hh := hg f hm
  have hb := massNorm_mul hf.l2 (hw.1.1.1.continuous.sub hu.smooth.continuous) (a:=d/4)
    fun p => he p trivial
  rw [jacobi_difference hj] at hh
  unfold N at hh
  rw [massNorm_smul _ hb.1,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  by_contra hn
  linarith only [hh,hb.2,mul_pos hd (hm.norm_pos hw.2.1 hn)]

theorem Trial.noncritical (h : ValleyPath c F P) (hH : H ∈ Ioo 0 c.HStar)
    (ht : Trial c.upper (c.lengthH F P H) d U)
    (he : Uniform univ (c.centerH F P H-U) (d/4)) : deriv (c.lengthH F P) H ≠ 0 := by
  intro h0
  obtain ⟨f,hf,ha,hj,hn⟩ := h.length_stationary hH h0
  exact hn (ht.gap.excludes h.lines (h.waveH hH).1 ht.domain ht.positive he hf ha hj)

end PeriodLaw
end Tangential
