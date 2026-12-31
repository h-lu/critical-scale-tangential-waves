module
public import Proofs.Continuation.Growth

/-! The section-data theorem applies to polynomially growing variations,
even when they do not belong to the periodic operator domain. -/
@[expose] public noncomputable section
namespace Tangential
open Data MeasureTheory
variable {c : Cells} {U W v w : Field}

structure SlowJacobi (U v : Field) : Prop where
  reg : ContDiff ℝ 2 v
  eq : ∀ x, -lap v x + 2*U x*v x = 0
  growth : SubexpZ v

lemma SlowJacobi.add (h : SlowJacobi U v) (k : SlowJacobi U w) : SlowJacobi U (v+w) := by
  refine ⟨h.reg.add k.reg,fun x => ?_,h.growth.add k.growth⟩
  rw [lap_add h.reg.contDiffAt k.reg.contDiffAt,Pi.add_apply]
  linear_combination h.eq x + k.eq x

lemma SlowJacobi.smul (h : SlowJacobi U v) (a : ℝ) : SlowJacobi U (a • v) := by
  refine ⟨h.reg.const_smul a,fun x => ?_,h.growth.smul _⟩
  simp only [lap_smul,Pi.smul_apply,smul_eq_mul]
  linear_combination a * h.eq x

lemma SlowJacobi.sub (h : SlowJacobi U v) (k : SlowJacobi U w) : SlowJacobi U (v-w) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using h.add (k.smul (-1))

lemma EvenZ.scaled (he : EvenZ v) (c : Cells) : EvenZ (c.normalized v) := by
  intro s z
  simp only [Cells.normalized,neg_div,he _ _]

namespace Cells.Lines
variable (hc : c.Lines) (hw : PositiveCell c.upper W) (hv : SlowJacobi (c.U W) v)
include hc hv

lemma slow_field {ν : ℝ} (hν : 0 < ν) :
    c.DifferenceField (c.normalized W) (c.normalized W) ν (c.normalized v) := by
  refine ⟨?_,?_,hv.growth.normalized hc ν hν⟩
  · rw [normalize_eq]
    exact (smooth_dilate hv.reg c.unitScale).const_smul c.v₀⁻¹
  intro x
  rw [normalize_eq,normalize_eq,lap_smul,lap_dilate hv.reg,hc.unitScale_sq,V_scale]
  simp only [Pi.smul_apply,smul_eq_mul,dilate,scaleLine]
  have he := hv.eq (c.unitScale*x.1,c.unitScale*x.2)
  simp only [U,Pi.sub_apply,liftLine] at he
  linear_combination c.v₀⁻¹^2 * he

include hw
lemma slow_unique (hs : sectionData (c.normalized v) 0 = 0) : v = 0 := by
  obtain ⟨ν,hν,hu⟩ := hc.unique_data
  have h := hc.slow_field hv hν
  have h0 : c.DifferenceField (c.normalized W) (c.normalized W) ν 0 := by
    simpa only [sub_self] using h.sub h
  have he := (hu _ _ (hc.normalized hw) (hc.normalized hw) 0).1 _ _ h h0
    (by rw [hs]; simp [sectionData]; rfl)
  rw [← hc.unscale_normalized v,he]
  ext x
  simp [unscale,dilate]

lemma slow_even (he : EvenZ v) (hs : c.signal v 0 = 0) : v = 0 := by
  have hd := (hc.slow_field hv (show (0:ℝ) < 1 by norm_num)).1.differentiable (by decide)
  apply hc.slow_unique hw hv
  rw [data_eq,Prod.mk_eq_zero]
  rw [signal,zero_mul,average_eq] at hs
  exact ⟨(mul_eq_zero.mp hs).resolve_left multiplier_pos.ne',
    by simp [observe,dot,row,(he.scaled c).dy_zero hd]⟩

end Cells.Lines
end Tangential
