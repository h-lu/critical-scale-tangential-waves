module
public import Proofs.StressIso.Lift

/-! The weak first and second derivatives survive angular rescaling of a graph limit. -/
@[expose] public noncomputable section
namespace Tangential.StressGraph
open Set Filter MeasureTheory Galerkin
open scoped ContDiff Topology RealInnerProductSpace

variable {T r : ℝ} {f g h : Field} {F G : ℕ → Field} {c : Cells}
namespace Lift

lemma smul (hf : Lift T F f) (a : ℝ) : Lift T (fun n => a • F n) (a • f) :=
  ⟨hf.toInMass.smul tendsto_const_nhds,fun n => (hf.smooth n).smul a,congrArg (a • ·) hf.per,
    hf.meas.const_smul _⟩

lemma scale (hf : Lift T F f) (hr : 0 < r) (he : r*tau = T) :
    Lift tau (fun n => stretch r (F n)) (stretch r f) :=
  ⟨hf.toInMass.stretch hr he,fun n => (hf.smooth n).stretch he,hf.per.stretch he,
    hf.meas.comp_measurable (measurable_stretch _)⟩

lemma partial_lim {e : Pt} (hf : Lift T F f) (hg : Lift T G g) (ht : 0 < T)
    (hu : ∀ n, Partial e (F n) (G n)) : Partial e f g := by
  apply (partial_iff (hf.local_int ht) (hg.local_int ht)).mpr
  intro φ hφ
  have hh : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  refine tendsto_nhds_unique (hg.test ht hφ.1.continuous hφ.2.1)
    ((hf.test ht hh (hφ.2.1.fderiv_apply ℝ e)).neg.congr' ?_)
  exact Eventually.of_forall fun n => ((partial_iff (hu n).locallyIntegrableOn
    (hu n).locallyIntegrableOn_deriv).mp (hu n) φ hφ).symm

lemma closed_jet (hf : Lift tau F f) (hg : Lift tau (fun n => dx (F n)) g)
    (hh : Lift tau (fun n => dy (F n)) h) :
    WeakJet univ (f,g,h) ∧ PeriodJet tau (f,g,h) ∧ SquareJet (slab tau) (f,g,h) := by
  have hu n := weak_jet_iff.mp ((hf.smooth n).form tau_pos).1
  exact ⟨weak_jet_iff.mpr ⟨hf.partial_lim hg tau_pos (fun n => (hu n).1),
    hf.partial_lim hh tau_pos (fun n => (hu n).2)⟩,⟨hf.per,hg.per,hh.per⟩,hf.last,hg.last,hh.last⟩

end Lift

variable {b : Frame c T} {x : H T} {u : ℕ → D T}

lemma component_limit (hu : Tendsto (fun n => b.input (u n)) atTop (𝓝 x)) (i : Fin 7) :
    Tendsto (fun n => D.embed (D.entry i (u n))) atTop (𝓝 (b.component i x)) := by
  simpa only [Function.comp_def,b.component_input] using ((b.component i).continuous.tendsto x).comp hu

lemma base_limit (hu : Tendsto (fun n => b.input (u n)) atTop (𝓝 x)) :
    Lift T (fun n => (u n).val) (b.B x) :=
  ⟨b.in_mass hu,fun n => (u n).good,b.period _,(b.B x).continuous.stronglyMeasurable⟩

lemma position_limit (hu : Tendsto (fun n => b.input (u n)) atTop (𝓝 x)) :
    InMass (some T) (fun n p => p.1 * (u n).val p) (fun p => p.1 * b.B x p) := by
  refine InMass.identify (fun n => (u n).good.position.l2) (component_limit hu 6) (fun p => ?_)
  have ht := ((b.at_point p).tendsto _).comp hu
  simp only [Function.comp_def,b.B_input] at ht
  exact ht.const_mul _

structure GraphLimit (F : ℕ → Field) (v : GraphJet) : Prop where
  val : Lift tau F v.1.1
  x : Lift tau (fun n => dx (F n)) v.1.2.1
  y : Lift tau (fun n => dy (F n)) v.1.2.2
  xx : Lift tau (fun n => dx (dx (F n))) v.2.1
  xy : Lift tau (fun n => dx (dy (F n))) v.2.2.1
  yy : Lift tau (fun n => dy (dy (F n))) v.2.2.2
  pos : InMass (some tau) (fun n p => p.1 * F n p) (fun p => p.1 * v.1.1 p)

variable {v : GraphJet}

lemma GraphLimit.domain (hv : GraphLimit F v) : GraphDomain v := by
  refine ⟨fun j hj => ?_,hv.pos.last⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
  rcases hj with rfl|rfl|rfl
  · exact hv.val.closed_jet hv.x hv.y
  · have hm : Lift tau (fun n => dy (dx (F n))) v.2.2.1 := by
      simp only [← commute (c2 (hv.val.smooth _).smooth)]
      exact hv.xy
    exact hv.x.closed_jet hv.xx hm
  exact hv.y.closed_jet hv.xy hv.yy

lemma GraphLimit.norm (hv : GraphLimit F v) :
    Tendsto (fun n => graphNorm (graphJet (F n))) atTop (𝓝 (graphNorm v)) :=
  ((((((hv.val.norm.add hv.x.norm).add hv.y.norm).add hv.xx.norm).add hv.xy.norm).add
    hv.yy.norm).add hv.pos.norm)

theorem graph_limit (hu : Tendsto (fun n => b.input (u n)) atTop (𝓝 x))
    (hr : 0 < r) (he : r*tau = T) :
    ∃ v, GraphLimit (fun n => stretch r (u n).val) v ∧ v.1.1 = stretch r (b.B x) := by
  obtain ⟨g,hg⟩ := lift_limit (component_limit hu 1)
  obtain ⟨h,hh⟩ := lift_limit (component_limit hu 2)
  obtain ⟨s,hs⟩ := lift_limit (component_limit hu 3)
  obtain ⟨t,ht⟩ := lift_limit (component_limit hu 4)
  obtain ⟨w,hw⟩ := lift_limit (component_limit hu 5)
  refine ⟨((stretch r (b.B x),stretch r g,r • stretch r h),
    stretch r s,r • stretch r t,r^2 • stretch r w),
    ⟨(base_limit hu).scale hr he,hg.scale hr he,?_,hs.scale hr he,?_,?_,
      (position_limit hu).stretch hr he⟩,rfl⟩
  · simp only [dy_stretch]
    exact (hh.scale hr he).smul r
  · simp only [dy_stretch,dx_smul,dx_stretch]
    exact (ht.scale hr he).smul r
  · simp only [ddy_stretch]
    exact (hw.scale hr he).smul (r^2)

end Tangential.StressGraph
