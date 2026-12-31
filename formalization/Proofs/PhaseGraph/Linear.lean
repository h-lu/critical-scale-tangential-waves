module
public import Proofs.PhaseGraph.Principal

/-! Connect the fixed-period linearization with the physical Jacobi operator, including forced regularity. -/
@[expose] public noncomputable section
namespace Tangential.PhaseGraph
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {c : Cells} {T L r : ℝ}
  {x y z : H T} {u v : Field}

variable (b : Frame c T) (d : Frame c L)

variable (hr : 0 < r) (he : r*L = T)

def op (r : ℝ) (x : H T) : H T →L[ℝ] H T :=
  b.principal r - (2:ℝ) • b.prod x

lemma op_apply (r : ℝ) (x y : H T) :
    op b r x y = b.principal r y - (2:ℝ) • b.prod x y := rfl

lemma jac (r : ℝ) (x y : H T) :
    op b r x y = b.J x y + (r^2-1) • b.angularOp y := by
  rw [op_apply,b.principal_apply,b.J_apply]
  abel

lemma green (r : ℝ) (x y z : H T) :
    ⟪op b r x y,b.R z⟫ = ⟪b.R y,op b r x z⟫ := by
  rw [jac,jac,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    b.J_green,b.angular_green]

include hr he in
lemma transport (x y : H T) :
    mass he (op b r x y) = d.J (b.periodMap d he x) (b.periodMap d he y) := by
  rw [op_apply,map_sub,map_smul,principal b d hr,product b d hr,d.J_apply]

include hr he in
lemma physical (hx : Core T (b.B x)) :
    b.periodMap d he x = d.input ⟨_,hx.stretch he⟩ := by
  apply d.B_injective
  dsimp only
  rw [read b d hr,d.B_val]

include hr he d in
lemma forced (hx : Core T (b.B x)) (w : D T) (hy : op b r x y = D.embed w) :
    Core T (b.B y) := by
  have hh := transport b d hr he x y
  rw [hy,mass_embed b hr,physical b d hr he hx] at hh
  have hz := d.jacobi_core _ _ hh.symm
  rw [read b d hr] at hz
  have ht := hz.stretch (back hr he)
  rwa [stretch_inv hr] at ht

include hr he d in
lemma kernel (hx : Core T (b.B x)) :
    op b r x y = 0 ↔
      CellKernel (some L) (c.U (stretch r (b.B x))) (stretch r (b.B y)) := by
  have hh := transport b d hr he x y
  rw [physical b d hr he hx] at hh
  constructor
  · intro h
    rw [h,map_zero] at hh
    rw [← read b d hr he y]
    exact d.J_kernel _ hh.symm
  intro h
  obtain ⟨v,hv,hf⟩ := d.J_preimage ⟨_,hx.stretch he⟩ h
  have ht : v = b.periodMap d he y := d.B_injective (hf.trans (read b d hr he y).symm)
  apply mass_inj b d hr he
  rw [hh,← ht,hv,map_zero]

end Tangential.PhaseGraph
