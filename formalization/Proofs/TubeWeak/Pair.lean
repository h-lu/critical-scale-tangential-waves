module
public import Proofs.TubeWeak.Green

/-! Fiberwise integration of compact profile tests and their physical derivatives. -/
@[expose] public noncomputable section
namespace Tangential.TubeWeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}

abbrev H (g : Geometry) := Ico (0:ℝ) g.ell

variable (b : Setup g h R)
include b

lemma full (hr : TubeLap.Profile g h r) : L (panel g h) r := by
  have hi : L g.Ω (extend g h r) := testL ⟨_,hr.physical b⟩
  apply (b.toTube.pull_l2 hi).ae_eq
  filter_upwards [ae_restrict_mem panel_measurable] with p hp using hr.pull b (panel_subset hp)

lemma on_line (hr : TubeLap.Profile g h r) (y : ℝ) : Fiber g h y r :=
  fiber_cont b.toTube hr.smooth.continuous y

lemma weighted (hf : L g.Ω f) (hr : TubeLap.Profile g h r) :
    Integrable (Reflection.inner g h (g.tubeField h f) r)
      ((volume.restrict (H g)).prod (ν g h)) := by
  rw [← panel_prod]
  exact panel_int b.geo (b.toTube.pull_l2 hf) (full b hr)

lemma integrable (hf : L g.Ω f) (hr : TubeLap.Profile g h r) :
    IntegrableOn (g.projected h r f) (H g) :=
  (weighted b hf hr).integral_prod_left

lemma periodic (hr : TubeLap.Profile g h r) (f : Field) :
    Function.Periodic (g.projected h r f) g.ell := by
  intro y
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    simp only [Reflection.inner,Reflection.tube_period b.geo,hr.periodic s y,factor_period b.geo]

lemma integral (hf : L g.Ω f) (hr : TubeLap.Profile g h r) :
    (∫ p in panel g h, Reflection.inner g h (g.tubeField h f) r p) =
      ∫ y in H g, g.projected h r f y := by
  change (∫ p, Reflection.inner g h (g.tubeField h f) r p ∂μ (panel g h)) = _
  rw [panel_prod]
  exact integral_prod _ (weighted b hf hr)

lemma op_zero (hr : TubeLap.Profile g h r) {x : Pt} (hx : x ∉ zone g) :
    op h V (extend g h r) x = 0 := by
  have ht := ReflectLift.support b.toTube hr.toTab b.input.1
  have he : extend g h r =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport (extend g h r)).isOpen_compl.mem_nhds
      (mt (@ht x) hx)] with y hy using image_eq_zero_of_notMem_tsupport hy
  simp only [op,lap,Pi.add_apply,(dx_congr (dx_congr he)).eq_of_nhds,
    (dy_congr (dy_congr he)).eq_of_nhds,he.eq_of_nhds,dx_zero,dy_zero,Pi.zero_apply,
    add_zero,mul_zero]

lemma test_eval (hf : L g.Ω f) (hr : TubeLap.Profile g h r) (hV : ContDiffOn ℝ ∞ V g.Ω) :
    eval g h V f (extend g h r) = h * ∫ y in H g, g.projected h (TubeLap.D g h V r) f y := by
  have he (x) (hx : x ∉ zone g) : f x * op h V (extend g h r) x = 0 :=
    mul_eq_zero_of_right _ (op_zero b hr hx)
  rw [eval,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    he x (mt (fun h => zone_subset b.geo h) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero he,b.toTube.volume_eq,
    ← integral b hf (hr.action b hV),← integral_const_mul]
  apply setIntegral_congr_fun panel_measurable
  intro p hp
  have ha := (factor_pos b.geo (panel_subset hp)).ne'
  dsimp only
  rw [Reflection.inner,TubeLap.read b.geo (panel_subset hp) (hr.physical b).1
    (fun _ hq => hr.pull b hq)]
  change _ = h * (f (chart g h p) * _ / factor g h p)
  field_simp

end Tangential.TubeWeak
