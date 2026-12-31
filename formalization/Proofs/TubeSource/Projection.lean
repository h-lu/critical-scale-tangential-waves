module
public import Proofs.TubeSource.Realize

/-! The continuous scalar representatives coincide everywhere with actual section integrals. -/
@[expose] public noncomputable section
namespace Tangential.TubeSource
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift TubeLap Wall Deformation TubeWeak TubeMoment
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η : ℝ} {R r φ ψ u f V : Field} {v : Jet} {w : Double}
  {q : Line} {y : ℝ}

variable (b : Setup g h R)
include b

lemma truncate (hr : TubeLap.Profile g h r) (u : Field) (y : ℝ) :
    g.sectionPair h u r y = ∫ s in band h, Reflection.inner g h u r (y,s) := by
  have hz : ∀ s ∉ band h, Reflection.inner g h u r (y,s) = 0 := by
    intro s hs
    rw [Reflection.inner,hr.zero (y,s) hs,mul_zero,zero_div]
  rw [fiber_eq,setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hs => hz _ (mt (fun hn => band_in b hn) hs)

lemma projected_smooth (hr : TubeLap.Profile g h r) (hf : ContDiffOn ℝ ∞ f g.Ω) :
    ContDiff ℝ ∞ (g.projected h r f) := by
  have hw : ContDiffOn ℝ ∞ (g.tubeField h f) (cover g h) :=
    hf.comp (chart_smooth b.geo h).contDiffOn (fun _ hp => zone_subset b.geo (maps b.geo hp))
  have hd : ContDiffOn ℝ ∞ (Reflection.inner g h (g.tubeField h f) r) (cover g h) :=
    (hw.mul hr.smooth.contDiffOn).div (factor_smooth b.geo h).contDiffOn
      fun _ hp => (factor_pos b.geo hp).ne'
  let I := Icc (-(2/√h)) (2/√h)
  let : MeasureSpace I := Measure.Subtype.measureSpace
  have hi : Integrable (fun _ : I => (1:ℝ)) :=
    (integrableOn_iff_comap_subtypeVal (f:=fun _ : ℝ => (1:ℝ)) (μ:=volume) (s:=I)
      measurableSet_Icc).mp (continuousOn_const.integrableOn_compact isCompact_Icc)
  have hh := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n:=⊤) hi
    (continuous_subtype_val (p:=fun s : ℝ => s ∈ I)) cover_open hd
    (U:=univ) (fun _ _ v => band_in b v.2)
  rw [← contDiffOn_univ]
  apply hh.congr
  intro y _
  simp only [Geometry.projected,truncate b hr,one_smul]
  exact (integral_subtype measurableSet_Icc
    (fun s => Reflection.inner g h (g.tubeField h f) r (y,s))).symm

lemma projected_ae (hf : f =ᵐ[μ g.Ω] u) (hr : TubeLap.Profile g h r) :
    g.projected h r f =ᵐ[volume] g.projected h r u := by
  have hp : ∀ᵐ p ∂μ (panel g h), g.tubeField h f p = g.tubeField h u p :=
    restrict_panel (b.toTube.pull (P:=fun x => f x = u x) hf)
  have hy := panel_ae hp
  refine extend_ae b.geo.length (P:=fun y => g.projected h r f y = g.projected h r u y)
    (fun y => congrArg₂ Eq (TubeWeak.periodic b hr f y) (TubeWeak.periodic b hr u y)) ?_
  filter_upwards [hy] with y hh
  unfold Geometry.projected
  rw [fiber_eq,fiber_eq]
  exact integral_congr_ae (hh.mono fun s hs => by simp only [Reflection.inner,hs])

omit b in
lemma ClassicalMode.proj (k : ClassicalMode g h R V η w f) (hr : TubeLap.Profile g h r) :
    g.projected h r f = moment g h w.1.1 r :=
  ((projected_smooth k.setup hr (k.smooth.mono subset_closure)).continuous.ae_eq_iff_eq
    volume (TubeMoment.continuous k.toState hr).2).mp
      ((projected_ae k.setup k.val hr).trans (TubeMoment.continuous k.toState hr).1)

end Tangential.TubeSource
