module
public import Proofs.MomentSize.Projection

/-! Linearity of normal moments for continuous representatives and their physical mass classes. -/
@[expose] public noncomputable section
namespace Tangential.MomentSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLift Wall TubeMoment Deformation
open scoped RealInnerProductSpace

variable {g : Geometry} {h a η y : ℝ} {R r f u v : Field} {b : Setup g h R}
  {x : H g.Ω} {q : Line}


structure Regular (g : Geometry) (f : Field) : Prop where
  smooth : ContDiffOn ℝ ∞ f g.Ω
  mem : L g.Ω f

lemma Regular.closed (hg : g.Admissible) (hf : ContDiffOn ℝ ∞ f g.closed) : Regular g f :=
  ⟨hf.mono subset_closure,(domain hg).mass hf.continuousOn⟩

lemma Regular.add (hu : Regular g u) (hv : Regular g v) : Regular g (u+v) :=
  ⟨hu.smooth.add hv.smooth,hu.mem.add hv.mem⟩

lemma Regular.sub (hu : Regular g u) (hv : Regular g v) : Regular g (u-v) :=
  ⟨hu.smooth.sub hv.smooth,hu.mem.sub hv.mem⟩

lemma Regular.smul (hu : Regular g u) (t : ℝ) : Regular g (t • u) :=
  ⟨hu.smooth.const_smul t,hu.mem.const_smul t⟩

lemma scalar (b : Setup g h R) (hr : TubeLap.Profile g h r) (hf : Regular g f) :
    Scalar g.ell (g.projected h r f) :=
  ⟨TubeSource.projected_smooth b hr hf.smooth,TubeWeak.periodic b hr _⟩

lemma project_add (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hu : Regular g u) (hv : Regular g v) :
    g.projected h r (u+v) = g.projected h r u + g.projected h r v := by
  apply ((scalar b hr (hu.add hv)).smooth.continuous.ae_eq_iff_eq volume
    ((scalar b hr hu).add (scalar b hr hv)).smooth.continuous).mp
  filter_upwards [all_fibers b hu.mem,all_fibers b hv.mem] with t ht hj
  unfold Geometry.projected
  rw [Pi.add_apply,fiber_eq,fiber_eq,fiber_eq,← integral_add
    (fiber_int b.geo ht (TubeWeak.on_line b hr t)) (fiber_int b.geo hj (TubeWeak.on_line b hr t))]
  exact integral_congr_ae (Eventually.of_forall fun s => by
    simp only [Reflection.inner,tube_add,add_mul,add_div])

lemma project_smul (t : ℝ) : g.projected h r (t • u) = t • g.projected h r u :=
  funext (projected_smul g h r u t)

lemma project_sub (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hu : Regular g u) (hv : Regular g v) :
    g.projected h r (u-v) = g.projected h r u - g.projected h r v := by
  have he := project_add b hr hu (hv.smul (-1))
  rw [project_smul] at he
  simpa only [neg_one_smul,← sub_eq_add_neg] using he

lemma project_congr (b : Setup g h R) (hr : TubeLap.Profile g h r)
    (hu : Regular g u) (hv : Regular g v) (he : u =ᵐ[μ g.Ω] v) :
    g.projected h r u = g.projected h r v :=
  ((scalar b hr hu).smooth.continuous.ae_eq_iff_eq volume
    (scalar b hr hv).smooth.continuous).mp (TubeSource.projected_ae b he hr)

end Tangential.MomentSize
