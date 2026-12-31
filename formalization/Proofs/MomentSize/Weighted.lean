module
public import Proofs.PairLimit.Sequential

/-! An integral Cauchy bound in the inverse metric density on a tube panel. -/
@[expose] public noncomputable section
namespace Tangential.MomentSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall TubeMoment Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {x : H g.Ω} {q : Line}


def panelAbs (g : Geometry) (h : ℝ) (u v : Field) :=
  ∫ p in panel g h, |Reflection.inner g h u v p|

lemma schwarz {A B z : ℝ} (hB : 0 ≤ B) (hh : ∀ t : ℝ, 2*t*z ≤ A + t^2*B) :
    z^2 ≤ A * (B+1) := by
  have ht := hh (z/(B+1))
  have hp : 0 < B+1 := by positivity
  apply le_of_mul_le_mul_left _ hp
  field_simp at ht
  linarith only [ht,sq_nonneg z]

lemma nonneg (b : Tube g h) (v : Field) : 0 ≤ normSq g h v := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem panel_measurable] with p hp
  exact div_nonneg (mul_self_nonneg _) (factor_pos b.geo (panel_subset hp)).le

lemma panel_sq (b : Tube g h) (hu : L (panel g h) u) (hv : L (panel g h) v) :
    panelAbs g h u v ^ 2 ≤ normSq g h u * (normSq g h v + 1) := by
  refine schwarz (nonneg b v) (fun t => ?_)
  have hh := (panel_int b.geo hu hv).abs.const_mul (2*t)
  have hf := panel_int b.geo hu hu
  have hg := (panel_int b.geo hv hv).const_mul (t^2)
  unfold panelAbs normSq
  rw [← integral_const_mul,← integral_const_mul,← integral_add hf hg]
  apply integral_mono_ae hh (hf.add hg)
  filter_upwards [ae_restrict_mem panel_measurable] with p hp
  have hw := factor_pos b.geo (panel_subset hp)
  simp only [Pi.add_apply,Reflection.inner,abs_div,abs_mul,abs_of_pos hw]
  field_simp
  have ht := sq_nonneg (|u p| - t * |v p|)
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at ht
  linarith only [ht]

end Tangential.MomentSize
