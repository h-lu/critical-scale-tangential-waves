module
public import Proofs.PhaseDisk.Origin

/-! Normal graph and mass coordinates under a change of angular period. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

def mass (he : r*L = T) : H T →L[ℝ] H L :=
  (D.embed.comp (D.rescale he)).extendOfNorm D.embed

include b in
lemma mass_embed (hr : 0 < r) (he : r*L = T) (w : D T) :
    mass he (D.embed w) = D.embed (D.rescale he w) := by
  refine LinearMap.extendOfNorm_eq (f:=D.embed.comp (D.rescale he)) (D.embed_dense b)
    ⟨√r⁻¹,fun v => ?_⟩ w
  rw [LinearMap.comp_apply,D.norm,D.norm]
  exact (massNorm_stretch v.good.l2 hr he).le

lemma back (hr : 0 < r) (he : r*L = T) : r⁻¹*T = L := by
  rw [← he,inv_mul_cancel_left₀ hr.ne']

include b d in
lemma mass_cancel (hr : 0 < r) (he : r*L = T) (x : H T) :
    mass (back hr he) (mass he x) = x := by
  refine (D.embed_dense b).induction_on (p:=fun y => mass (back hr he) (mass he y) = y) x
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro w
  rw [mass_embed b hr,mass_embed d (inv_pos.mpr hr)]
  exact congrArg D.embed (Subtype.ext (stretch_inv hr w.val))

lemma graph_cancel (hr : 0 < r) (he : r*L = T) (x : H T) :
    d.periodMap b (back hr he) (b.periodMap d he x) = x := by
  refine b.input_dense.induction_on (p:=fun y =>
    d.periodMap b (back hr he) (b.periodMap d he y) = y) x
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro w
  rw [b.periodMap_input d hr,d.periodMap_input b (inv_pos.mpr hr)]
  exact congrArg b.input (Subtype.ext (stretch_inv hr w.val))

lemma read (hr : 0 < r) (he : r*L = T) (x : H T) :
    (d.B (b.periodMap d he x) : Field) = stretch r (b.B x) := by
  funext p
  refine b.input_dense.induction_on (p:=fun y =>
    d.B (b.periodMap d he y) p = b.B y (stretchPt r p)) x
      (isClosed_eq ((d.at_point _).comp (b.periodMap d he).continuous) (b.at_point _)) ?_
  intro w
  rw [b.periodMap_input d hr,d.B_val,b.B_val]
  rfl

end Tangential.PhaseGraph
