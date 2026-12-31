module
public import Proofs.Jet.Differentiate

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ a : ℝ} {F R : Family}

lemma quadratic_derivatives (hf : Reg F) (hr : Reg R) (hs : Solves δ F F R) :
    Same δ (lin (F+F) (X F)) (X R) ∧ Same δ (lin (F+F) (Y F)) (Y R) := by
  have he : Same δ (L F) (F * F + R) :=
    hs.mono fun _ ht y z hz => ht.2 y z hz.le
  constructor
  · filter_upwards [he.x,hf,hr] with t ht hf hr y z hz
    have hi := ht y z hz
    have h := (hf y).differentiable (by simp)
    simp only [X,L,Pi.add_apply,Pi.mul_apply,dx_add (h.mul h)
      ((hr y).differentiable (by simp)),dx_mul h h] at hi
    simp only [lin,L,X,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,lap_dx (hf y),hi]
    ring
  filter_upwards [he.y,hf,hr] with t ht hf hr y z hz
  have hi := ht y z hz
  have h := (hf y).differentiable (by simp)
  simp only [Y,L,Pi.add_apply,Pi.mul_apply,dy_add (h.mul h)
    ((hr y).differentiable (by simp)),dy_mul h h] at hi
  simp only [lin,L,Y,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,lap_dy (hf y),hi]
  ring

theorem bootstrap (ha : 0 < a) (hp : Positive δ a (F+F))
    (hs : Solves δ F F R) (h : Full δ F) (hr : ∀ n, Depth δ n R) (n : ℕ) : Depth δ n F := by
  have hv := h.add h
  obtain ⟨hx,hy⟩ := quadratic_derivatives h.reg (hr 0).base.reg hs
  have hx' (m : ℕ) := ((hr (m+1)).2.1).of_same (lin_reg hv.reg h.reg.x) hx
  have hy' (m : ℕ) := ((hr (m+1)).2.2).of_same (lin_reg hv.reg h.reg.y) hy
  have hl : Full δ (L F) := ((h.mul h).add (hr 0).base).of_same h.reg.lap
    (hs.mono fun _ ht y z hz => ht.2 y z hz.le)
  induction n with
  | zero => exact h
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨ih,solve_lin ha hp hv (hx' 0).base h.reg.x (fun _ he hd => (gradient h hl he hd).1),
        solve_lin ha hp hv (hy' 0).base h.reg.y (fun _ he hd => (gradient h hl he hd).2)⟩
    | succ n =>
      exact ⟨ih,upgrade ha hp ih.2.1 (ih.add ih) (hx' _),upgrade ha hp ih.2.2 (ih.add ih) (hy' _)⟩

end Tangential.Wall.Jet
