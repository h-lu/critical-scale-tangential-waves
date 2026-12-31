module
public import Proofs.Continuation.Derivative

/-! Local continuation based at either symmetry axis, including at
possible turning points of the period. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin Filter
open scoped Topology
variable {c : Cells} {W v : Field} {T : ℝ}

structure AxisOrbit (c : Cells) (W : Field) (T : ℝ) : Prop where
  cell : PositiveCell c.upper W
  least : Least W T
  even : EvenZ W

lemma Cycle.axis (h : Cycle c W T) : AxisOrbit c W T := ⟨h.cell,h.least,h.even⟩
lemma AxisOrbit.half (h : AxisOrbit c W T) : AxisOrbit c (shift W (T/2)) T :=
  ⟨h.cell.shift _,h.least.shift _,h.even.shift_half h.least.2.1⟩
def AxisOrbit.core (h : AxisOrbit c W T) (hc : c.Lines) : D T :=
  ⟨W,h.cell.core hc.isUpper h.least.2.1⟩

namespace Galerkin.Frame
variable (b : Frame c T) (h : AxisOrbit c W T) {x y : H T} {u a : ℝ}

lemma axisDiff_equations (hx : EvenZ (b.B x))
    (he : b.axisDiff x u (a,y) = 0) :
    c.signal (b.B y) 0 = 0 ∧ EvenZ (b.B y) ∧ b.J x y = (-2*a) • b.angularOp x := by
  rw [b.axisDiff_apply,Prod.mk_eq_zero,sub_eq_zero] at he
  have hy : b.act .reverse y = y :=
    (congrArg _ he.2).trans ((b.evenPart_fixed _).trans he.2.symm)
  refine ⟨he.1,(b.even_iff _).mpr hy,?_⟩
  have hx' := (b.even_iff _).mp hx
  have hh := he.2
  rw [map_sub,map_smul,map_smul,b.evenPart_prod hx' hy,b.evenPart_angular hx'] at hh
  rw [J_apply,neg_mul,neg_smul,sub_eq_iff_eq_add,add_comm]
  exact hh.trans (sub_eq_add_neg ..)

lemma axisDiff_unit (u : ℝ) : IsUnit (b.axisDiff (b.input (h.core b.lines)) u) := by
  apply unit_of_compact_difference _ (b.axisDiff_compact ..)
  rintro ⟨a,y⟩ hy
  have hw : EvenZ (b.B (b.input (h.core b.lines))) := by rw [b.B_val]; exact h.even
  obtain ⟨hs,hev,he⟩ := b.axisDiff_equations hw hy
  let w := h.core b.lines
  let f := (-2*a) • (⟨_,w.good.angular⟩ : D T)
  have hf : b.J (b.input w) y = D.embed f := by
    rw [he,b.angularOp_input]
    exact (map_smul D.embed _ _).symm
  have hv := b.jacobi_core w f hf
  obtain ⟨ha,h0⟩ := b.lines.fixed_value h.cell h.least h.even hv hev
    (a:=a) (b.J_classical w y f hf).2 hs
  exact Prod.ext ha (b.B_injective (h0.trans (by simp)))

lemma axisEq_base :
    b.axisEq (c.signal W 0,1,b.input (h.core b.lines)) = 0 := by
  rw [b.axisEq_iff,b.axisValue_eq,b.B_val,b.core_equationMap]
  refine ⟨rfl,h.even,?_⟩
  change A c.upper W + _ = W*W
  simp only [one_pow,sub_self,zero_smul,add_zero]
  ext p
  simp only [A,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,liftLine]
  linarith only [h.cell.1.2 p]

abbrev AxisRoot (g : ℝ → ℝ × H T) := LocalRoot b.axisEq (c.signal W 0)
  (1,b.input (h.core b.lines)) g

theorem axis_root : ∃ g, b.AxisRoot h g :=
  implicit_chart (b.axisEq_analytic _) (b.axisEq_base h) (b.axisDiff_at _ _) (b.axisDiff_unit h _)

end Galerkin.Frame
end Tangential
