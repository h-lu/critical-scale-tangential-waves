module
public import Proofs.DeformTest.Trace

/-! Endpoint pairing of a scalar test with the translation derivative on any finite initial strip. -/
@[expose] public noncomputable section
namespace Tangential.DeformTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia

variable {c : Cells} {Z W f g : Field} {l : ℝ} {t : Option ℝ} {q : Line}

lemma endpoint (hl : 0 < l) (hf : NormalDecay f) (hd : Differentiable ℝ f)
    (hi : NormalDecay (dy f)) :
    (∫ p in slab l, dy f p) = sectionInt f l - sectionInt f 0 := by
  have ht := (hi.on_slab l).integrable
  rw [IntegrableOn,measure_region] at ht
  change (∫ p in region (some l), dy f p) = _
  rw [measure_region,integral_prod _ ht,sectionInt,sectionInt,← integral_sub (hf.slice l) (hf.slice 0)]
  apply integral_congr_ae
  filter_upwards [ht.prod_right_ae] with s hs
  have h : IntervalIntegrable (fun z => dy f (s,z)) volume 0 l := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le,integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hs
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun z => f (s,z)) (fun z _ => slice_y hd (s,z)) h
  rw [intervalIntegral.integral_of_le hl.le,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at he
  exact he

lemma green (hc : c.Lines) (hw : PositiveCell c.upper W) (hl : 0 < l) (hg : Probe t g) :
    (∫ p in slab l, cross (c.U W) (jet (dy W)) (jet g) p) =
      sectionInt (dy (dy W)*g) l - sectionInt (dy (dy W)*g) 0 := by
  have hh : SmoothRapid W := hw.higher hc.isUpper
  have hx := hh.y.x
  have hy := hh.y.y
  have hd := hg.smooth.differentiable (by simp)
  have hx' := hx.smooth.differentiable (by simp)
  have hy' := hy.smooth.differentiable (by simp)
  have hi : NormalDecay (dx (dx (dy W) * g)) := by
    rw [dx_mul hx' hd]
    exact (hx.x.decay.mul hg.bound).add (hx.decay.mul hg.x)
  have hj : NormalDecay (dy (dy (dy W) * g)) := by
    rw [dy_mul hy' hd]
    exact (hy.y.decay.mul hg.bound).add (hy.decay.mul hg.y)
  have he : cross (c.U W) (jet (dy W)) (jet g) =
      dx (dx (dy W)*g) + dy (dy (dy W)*g) := by
    rw [dx_mul hx' hd,dy_mul hy' hd]
    ext p
    have eqn := hw.lap_dy_eq hc.isUpper p
    simp only [lap,Cells.U,liftLine,cross,jet,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at eqn ⊢
    linear_combination -g p * eqn
  have h0 := region_dx_zero (hx'.mul hd) ((hx.decay.mul hg.bound).on_slab l).integrable
    (hi.on_slab l).integrable
  rw [he]
  simp only [Pi.add_apply]
  erw [integral_add (hi.on_slab l).integrable (hj.on_slab l).integrable]
  change (∫ p in region (some l), dx (dx (dy W)*g) p) + _ = _
  rw [h0,zero_add]
  exact endpoint hl (hy.decay.mul hg.bound) (hy'.mul hd) hj

def slope (W Z : Field) := proj Z (dy (dy W))

lemma slope_ne (h : Frame (dy W) Z) {z : ℝ} (hz : ∀ s, dy W (s,z) = 0) :
    slope W Z z ≠ 0 := by
  obtain ⟨a,ha,hb⟩ := h.aligned z
  have he : a = 0 := (mul_eq_zero.mp ((ha 0).symm.trans (hz 0))).resolve_right (h.pos _).ne'
  obtain ⟨b,hb',hb⟩ := hb he
  simp only [slope,proj,hb,mul_assoc,integral_const_mul]
  rw [show (∫ s, Z (s,z)*Z (s,z)) = 1 from h.unit _,mul_one]
  exact hb'

lemma section_value (W Z : Field) (q : Line) (z : ℝ) :
    sectionInt (dy (dy W)*test Z q) z = slope W Z z * q z := by
  simp only [sectionInt,test,Pi.mul_apply,transverse,← mul_assoc,integral_mul_const]
  rfl

lemma boundary (hc : c.Lines) (hw : PositiveCell c.upper W) (hl : 0 < l)
    (hz : UnitFrame W Z) (hq : Profile t q) :
    (∫ p in slab l, cross (c.U W) (jet (dy W)) (jet (test Z q)) p) =
      slope W Z l * q l - slope W Z 0 * q 0 := by
  rw [green hc hw hl (admissible hz hq),section_value,section_value]

end Tangential.DeformTest

