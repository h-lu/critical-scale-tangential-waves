module
public import Proofs.LevelAxis.Linear

/-! The antisymmetric form domain is the closed kernel of the scalar moment. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

variable {g : Geometry} {h a y : ℝ} {R f u : Field} {w : Double} {v : Jet}
  {x : graph g.Ω}

variable (b : Setup g h R)

include b in
lemma vanishes (hv : Anti g h R v) : g.projected h R v.1 =ᵐ[volume] 0 := by
  filter_upwards [same_proj b hv] with y hy
  have he := projected_smul g h R v.1 (-1) y
  rw [neg_one_smul,neg_one_mul] at he
  change g.projected h R (-v.1) y = g.projected h R v.1 y at hy
  change g.projected h R v.1 y = 0
  linarith only [he,hy]

include b in
lemma of_vanishes (hv : HOne g.Ω v) (hz : g.projected h R v.1 =ᵐ[Y g] 0) : Anti g h R v := by
  have hh : g.projected h R v.1 =ᵐ[volume] 0 :=
    TubeMoment.extend_ae b.geo.length (P:=fun y => g.projected h R v.1 y = 0)
      (fun y => congrArg (· = 0) (b.periodic v.1 y)) hz
  have he : ∀ᵐ p : Pt, g.projected h R v.1 p.1 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hh
  refine ⟨hv,by simpa only [neg_one_smul] using form_smul hv (-1),
    Eventually.of_forall fun _ => rfl,?_⟩
  filter_upwards [ae_restrict_of_ae he] with p hp
  rw [hp,mul_zero,zero_mul,zero_sub]
  rfl

def space (b : Setup g h R) : Submodule ℝ (graph g.Ω) :=
  ((trace b).comp (J g.Ω)).ker

lemma closed : IsClosed (space b : Set (graph g.Ω)) := ContinuousLinearMap.isClosed_ker _

instance complete : CompleteSpace (space b) := (closed b).completeSpace_coe

lemma iff_mem (hx : Rep x v) : Anti g h R v ↔ x ∈ space b := by
  change Anti g h R v ↔ trace b (J g.Ω x) = 0
  have hh := trace_rep b hx
  constructor
  · intro hv
    exact Lp.ext ((hh.trans (ae_restrict_of_ae (vanishes b hv))).trans (Lp.coeFn_zero ..).symm)
  intro he
  rw [he] at hh
  exact of_vanishes b hx.form (hh.symm.trans (Lp.coeFn_zero ..))

end Tangential.LevelAxis
