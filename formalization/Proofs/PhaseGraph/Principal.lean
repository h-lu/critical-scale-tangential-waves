module
public import Proofs.PhaseGraph.Scale

/-! The principal operator is an isomorphism at every positive speed. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

include b d in
lemma mass_inj (hr : 0 < r) (he : r*L = T) : Function.Injective (mass he) :=
  Function.LeftInverse.injective (mass_cancel b d hr he)

lemma graph_bij (hr : 0 < r) (he : r*L = T) : Function.Bijective (b.periodMap d he) := by
  refine ⟨Function.LeftInverse.injective (graph_cancel b d hr he),
    fun y => ⟨d.periodMap b (back hr he) y,?_⟩⟩
  simpa only [inv_inv] using graph_cancel d b (inv_pos.mpr hr) (back hr he) y

lemma principal (hr : 0 < r) (he : r*L = T) (x : H T) :
    mass he (b.principal r x) = b.periodMap d he x := by
  refine b.input_dense.induction_on (p:=fun z =>
    mass he (b.principal r z) = b.periodMap d he z) x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [b.principal_input,mass_embed b hr,b.periodMap_input d hr]
  change D.embed _ = D.embed (d.opCore _)
  exact congrArg D.embed (Subtype.ext (A_stretch c.upper r w.val).symm)

include d in
theorem principal_unit (hr : 0 < r) (he : r*L = T) : IsUnit (b.principal r) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hb := graph_bij b d hr he
  constructor
  · intro x y h
    apply hb.1
    rw [← principal b d hr he,← principal b d hr he,h]
  intro y
  obtain ⟨x,hx⟩ := hb.2 (mass he y)
  exact ⟨x,mass_inj b d hr he ((principal b d hr he x).trans hx)⟩

lemma product (hr : 0 < r) (he : r*L = T) (x y : H T) :
    mass he (b.prod x y) = d.prod (b.periodMap d he x) (b.periodMap d he y) := by
  refine b.input_dense.induction_on (p:=fun z =>
    mass he (b.prod z y) = d.prod (b.periodMap d he z) (b.periodMap d he y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  refine b.input_dense.induction_on (p:=fun z =>
    mass he (b.prod (b.input v) z) = d.prod (b.periodMap d he (b.input v))
      (b.periodMap d he z)) y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [b.prod_input,mass_embed b hr,b.periodMap_input d hr,b.periodMap_input d hr,d.prod_input]
  rfl

end Tangential.PhaseGraph
