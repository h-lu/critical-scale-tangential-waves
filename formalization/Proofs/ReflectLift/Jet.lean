module
public import Proofs.ReflectLift.Descend

/-! The projected jet and an exact lift of classical trial functions to the paired form domain. -/
@[expose] public noncomputable section
namespace Tangential.ReflectLift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection Wall Deformation

variable {g : Geometry} {h : ℝ} {R f : Field} {v : Jet}

def chord (g : Geometry) (h : ℝ) (R f : Field) (p : Pt) :=
  g.projected h R f p.1 * R p

def component (g : Geometry) (h : ℝ) (R f : Field) :=
  extend g h (chord g h R f)

def lift (g : Geometry) (h : ℝ) (R : Field) (v : Jet) : Double :=
  (v,(2 : ℝ) • jet (component g h R v.1) - v)

lemma form_c1 (hg : g.Admissible) (hf : ContDiff ℝ 1 f) : HOne g.Ω (jet f) :=
  ⟨smooth_weak hg.isOpen hf.contDiffOn,(domain hg).mass hf.continuous.continuousOn,
    (domain hg).mass (contDiff_dx (m:=0) hf (by simp)).continuous.continuousOn,
    (domain hg).mass (contDiff_dy (m:=0) hf (by simp)).continuous.continuousOn⟩

variable (b : Setup g h R)
include b

lemma chord_tab (f : Field) : Tab h g (chord g h R f) := by
  constructor
  · intro s y
    simp only [chord,b.periodic f y,b.input.2.2.2.1 y s]
  · intro p hp
    rw [chord,zero_off b hp,mul_zero]

lemma component_reg {n : ℕ∞} (hf : ContDiffOn ℝ n f g.Ω) :
    ContDiff ℝ n (component g h R f) :=
  smooth b.toTube (chord_tab b f) b.input.1
    (((regular b hf).comp contDiff_fst).mul (b.input.2.1.of_le (by simp)))

lemma lifted (hv : HOne g.Ω v) (hf : ContDiffOn ℝ 1 v.1 g.Ω) :
    g.reflectedD h R (lift g h R v) := by
  have hh := form_smul (form_c1 b.geo (component_reg b (n:=1) hf)) 2
  refine ⟨hv,?_,?_,?_⟩
  · simpa only [sub_eq_add_neg,neg_one_smul,lift] using form_add hh (form_smul hv (-1))
  · filter_upwards [ae_restrict_mem (outside_measurable b.geo)] with x hx
    change 2 * extend g h (chord g h R v.1) x - v.1 x = -v.1 x
    rw [off_tube b.toTube (not_lt.mpr hx.2),mul_zero,zero_sub]
  · filter_upwards [ae_restrict_mem cover_open.measurableSet] with p hp
    change 2 * extend g h (chord g h R v.1) (chart g h p) - v.1 (chart g h p) = _
    rw [on_tube b.toTube (chord_tab b v.1) hp,chord,← mul_assoc]
    rfl

end Tangential.ReflectLift
