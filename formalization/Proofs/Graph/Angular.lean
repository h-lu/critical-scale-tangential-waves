module
public import Proofs.Graph.Action

/-! The angular part of the operator and its pairing on the core. -/
public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Filter
open scoped RealInnerProductSpace
variable {T : ℝ} {c : Cells} {f g : Field}

lemma k_pair (ht : 0 < T) (hf : Core T f) (hg : Core T g) :
    pair (some T) f (K g) = pair (some T) (dy f) (dy g) := by
  have hh := (hf.form ht).pair.2.mul (hg.second.form ht).pair.2
  have hi := hf.second.l2.integrable_mul hg.second.l2
  have hj := hf.l2.integrable_mul hg.second.second.l2
  have he : (∫ x in region (some T), (dy f*dy g+f*dy (dy g)) x) = 0 := hh.y_zero
  rw [integral_add' hi hj] at he
  rw [pair,K,pair]
  simp only [Pi.mul_apply,Pi.neg_apply,mul_neg,integral_neg] at he ⊢
  exact (eq_neg_of_add_eq_zero_left he).symm

namespace Galerkin.Frame
variable (b : Frame c T)

lemma angular_green (x y : H T) : ⟪b.angularOp x,b.R y⟫ = ⟪b.R x,b.angularOp y⟫ := by
  refine b.input_dense.induction_on (p:=fun z => ⟪b.angularOp z,b.R y⟫ = ⟪b.R z,b.angularOp y⟫) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  refine b.input_dense.induction_on (p:=fun z => ⟪b.angularOp (b.input v),b.R z⟫ =
    ⟪b.R (b.input v),b.angularOp z⟫) y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro w
  rw [b.angularOp_input,b.angularOp_input,b.R_input,b.R_input,
    pair_of_ae (D.ae _) (D.ae _),pair_of_ae (D.ae _) (D.ae _)]
  change pair (some T) (K v.val) w.val = pair (some T) v.val (K w.val)
  rw [pair_comm,k_pair b.pos w.good v.good,k_pair b.pos v.good w.good,pair_comm]

lemma J_input_iff (w v : D T) : b.J (b.input w) (b.input v) = 0 ↔
    CellKernel (some T) (c.U w.val) v.val := by
  constructor
  · intro h
    rw [← b.B_val v]
    exact b.J_kernel w h
  intro h
  obtain ⟨y,hy,hv⟩ := b.J_preimage w h
  rw [show b.input v = y from b.B_injective ((b.B_val v).trans hv.symm),hy]

lemma J_green_right (w x y : H T) : ⟪b.R y,b.J w x⟫ = ⟪b.J w y,b.R x⟫ :=
  (b.J_green w y x).symm

end Galerkin.Frame
end Tangential

