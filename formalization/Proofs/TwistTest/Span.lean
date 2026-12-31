module
public import Proofs.TwistTest.Translation

/-! Transport the one-dimensional nullspace and identify its representative on the normalized slab. -/
@[expose] public noncomputable section
namespace Tangential.TwistTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia DeformTest Floquet
open scoped ComplexConjugate
open DeformMove Rates

variable {c : Cells} {T β η : ℝ} {W Z : Field}

lemma difference {v w : CDouble} {z : ℂ} (hd : twistD T β Z (v - z • w))
    (hm : cMass T (v - z • w) ≤ 0) :
    v.1.1 =ᵐ[volume.restrict (slab T)] fun p => z * w.1.1 p := by
  let u := (v - z • w).1
  have hv : TwistDomain T β u := hd.1
  have hn : ∀ p, 0 ≤ dot u.1 u.1 p := fun p => by rw [dot_sq]; positivity
  change twistMass T u ≤ 0 at hm
  rw [mass_dot hv] at hm
  have hh := (integral_eq_zero_iff_of_nonneg hn (dot_int hv.l2 hv.l2)).mp
    (le_antisymm hm (integral_nonneg hn))
  filter_upwards [hh] with p hp
  change dot u.1 u.1 p = 0 at hp
  rw [dot_sq,sq_eq_zero_iff,norm_eq_zero] at hp
  exact sub_eq_zero.mp hp

lemma translate_value (hc : c.Lines) (hw : Wave c.upper W T) (a : ℝ) (z : ℂ) (p : Pt) :
    z * (complexMap hc a (kernelJet W,kernelJet W)).1.1 p =
    z / (↑(c.v₀⁻¹*c.unitScale) : ℂ) * (dy (c.normalized (shift W a)) p : ℂ) := by
  have h := hw.1.smooth hc.isUpper
  rw [Cells.normalize_eq,dy_smul,dy_dilate ((smooth_shift h a).differentiable (by simp)),
    dy_shift (h.differentiable (by simp)),smul_smul,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_mul (c.v₀⁻¹*c.unitScale) (dilate (shift (dy W) a) c.unitScale p)]
  have hn := Complex.ofReal_ne_zero.mpr (mul_pos (inv_pos.mpr hc.v₀_pos) hc.unitScale_pos).ne'
  rw [← mul_assoc,div_mul_cancel₀ _ hn]
  rfl

theorem period_counts (hc : c.Planar) (hw : Wave c.upper W T) (hz : UnitFrame W Z)
    (hη : η ∈ Icc (0:ℝ) 1) (a β : ℝ) :
    PeriodCounts c (shift W a) (rescaled c (shift Z a)) (√c.v₀*T) η β := by
  have h := Ends.facts hc hw
  have hl := complex_laws hz h.matched T β hη
  have ht := complex_change hc.1 hw Z a η β
  constructor
  · intro hb
    have hh := integer_counts hc hw hz hη hb
    refine ⟨ht.negative.mpr hh.1,(ht.nullity hl.add).mpr hh.2,fun v hv => ?_⟩
    obtain ⟨w,rfl⟩ := (complexMap hc.1 a).surjective v
    have hw' := (ht.null hl.add w).mp hv
    have he := translation h hz hb hη
    obtain ⟨z,hz'⟩ := hl.span hw' he hh.2.2
    have hd := hl.sub hw'.1 (hl.scalar he.1 z)
    have hd' := (ht.dom _).mpr hd
    have hm := (ht.mass _ hd).trans_le (mul_nonpos_of_nonneg_of_nonpos ht.pos.le hz')
    rw [map_sub,map_smul] at hd' hm
    exact ⟨_,(difference hd' hm).trans (EventuallyEq.of_eq (funext (translate_value hc.1 hw a z)))⟩
  · intro hb
    have hh := other_counts hc hw hz hη hb
    exact ⟨ht.negative.mpr hh.1,(ht.nullity hl.add).mpr hh.2⟩

end Tangential.TwistTest

