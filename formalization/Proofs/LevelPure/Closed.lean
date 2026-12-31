module
public import Proofs.LevelPure.Space

/-! Closedness of the symmetric space and reconstruction from a smooth moment. -/
@[expose] public noncomputable section
namespace Tangential.LevelPure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open TubeMoment ReflectLift
open scoped RealInnerProductSpace

variable {g : Geometry} {h a k d : ℝ} {R u f V r : Field} {v : Jet}
  {x y : graph g.Ω} {q : Line}
variable (b : Setup g h R)

lemma closed : IsClosed (space b : Set (graph g.Ω)) := by
  apply IsSeqClosed.isClosed
  intro s x hs hx
  have hf : ∀ n, Fixed b (s n) := hs
  have hj := ((J g.Ω).continuous.tendsto x).comp hx
  obtain ⟨i,hi,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  have ht := ((LevelAxis.trace b).continuous.tendsto _).comp (hj.comp hi.tendsto_atTop)
  obtain ⟨j,hj',hd⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hp : ∀ᵐ p ∂μ (panel g h),
      Tendsto (fun n => J g.Ω (s (i n)) (chart g h p)) atTop (𝓝 (J g.Ω x (chart g h p))) :=
    restrict_panel (b.toTube.pull ha)
  constructor
  · filter_upwards [outside_ae ha,ae_all_iff.mpr (fun n => (hf n).1)] with z hz hu
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr fun n => (hu (i n)).symm)
  have hq : ∀ᵐ p ∂μ (panel g h), Tendsto
      (fun n => LevelAxis.trace b (J g.Ω (s (i (j n)))) p.1)
        atTop (𝓝 (LevelAxis.trace b (J g.Ω x) p.1)) := lift_first hd
  filter_upwards [hp,hq,ae_all_iff.mpr (fun n => (hf n).2)] with p h₁ h₂ he
  exact tendsto_nhds_unique (h₁.comp hj'.tendsto_atTop)
    ((h₂.mul_const _).congr fun n => (he (i (j n))).symm)

instance complete : CompleteSpace (space b) := (closed b).completeSpace_coe

def lift (g : Geometry) (h : ℝ) (R : Field) (q : Line) := extend g h (liftLine q * R)

include b in
lemma pure (hq : Scalar g.ell q) : Pure g h R (jet (lift g h R q)) := by
  have he := TubeWeak.separated b (TubeLap.base b) hq.smooth hq.periodic
  rw [mirror_self b] at he
  exact he

lemma reconstruct (hx : Rep x v) (hm : x ∈ space b) (hq : Scalar g.ell q)
    (he : g.projected h R v.1 =ᵐ[volume] q) : Rep x (jet (lift g h R q)) := by
  have hp := pure b hq
  obtain ⟨z,hz⟩ := encode (f:=jet (lift g h R q)) hp.1
  have ht := LevelAxis.trace_rep b hx
  have hs : Fixed b x := hm
  suffices J g.Ω x = J g.Ω z by
    rw [Wall.J_injective b.geo.isOpen this]
    exact hz
  apply Lp.ext
  refine EventuallyEq.trans (g:=lift g h R q) ?_ hz.val.symm
  apply b.toTube.transfer
  · have h : LevelAxis.trace b (J g.Ω x) =ᵐ[LevelAxis.Y g] q :=
      ht.trans (ae_restrict_of_ae he)
    filter_upwards [hs.2,lift_first h,ae_restrict_mem panel_measurable] with p hp' ht' hh
    rw [hp',ht',lift,on_tube b.toTube (hq.test (TubeLap.base b)).toTab (panel_subset hh)]
    rfl
  filter_upwards [hs.1,ae_restrict_mem (outside_measurable b.geo)] with p hp' hh
  rw [hp',lift,off_tube b.toTube (not_lt.mpr hh.2)]

end Tangential.LevelPure
