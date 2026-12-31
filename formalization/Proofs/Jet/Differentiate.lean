module
public import Proofs.Jet.Gradient

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {δ a : ℝ} {F V : Family} {n : ℕ}

def lin (V F : Family) : Family := L F - V * F

lemma lin_reg (hv : Reg V) (hf : Reg F) : Reg (lin V F) := hf.lap.sub (hv.mul hf)

lemma lin_x (hv : Reg V) (hf : Reg F) : Same δ (lin V (X F)) (X (lin V F) + X V*F) := by
  apply Same.of_eq
  filter_upwards [hv,hf] with t hv hf y
  have h₁ := (hv y).differentiable (by simp)
  have h₂ := (hf y).differentiable (by simp)
  simp only [lin,L,X,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dx (hf y),
    dx_sub ((Layer.Model.lap_reg (hf y)).differentiable (by simp)) (h₁.mul h₂),dx_mul h₁ h₂]
  abel

lemma lin_y (hv : Reg V) (hf : Reg F) : Same δ (lin V (Y F)) (Y (lin V F) + Y V*F) := by
  apply Same.of_eq
  filter_upwards [hv,hf] with t hv hf y
  have h₁ := (hv y).differentiable (by simp)
  have h₂ := (hf y).differentiable (by simp)
  simp only [lin,L,Y,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,lap_dy (hf y),
    dy_sub ((Layer.Model.lap_reg (hf y)).differentiable (by simp)) (h₁.mul h₂),dy_mul h₁ h₂]
  abel

lemma solve_lin (ha : 0 < a) (hp : Positive δ a V)
    (hv : Full δ V) (hr : Full δ (lin V F)) (hf : Reg F)
    (hb : ∀ e, 0 < e → e < δ → Moderate e F) : Full δ F := by
  refine ⟨hf,fun e he hd n => linear he ha ?_ ?_ (hb e he hd)
    (hv.series e he hd n) (hr.series e he hd n)⟩
  · exact hp.mono fun _ ht y z hz => ht y z (hz.trans hd.le)
  filter_upwards [hf] with t ht
  exact ⟨fun y => c2 (ht y),fun y z _ => (add_sub_cancel _ _).symm⟩

lemma linear_derivatives (h : Depth δ n F)
    (hv : Depth δ (n+1) V) (hr : Depth δ (n+1) (lin V F)) :
    Depth δ n (lin V (X F)) ∧ Depth δ n (lin V (Y F)) := by
  have hf := h.base
  have hk := hv.base
  exact ⟨(hr.2.1.add (hv.2.1.mul h)).of_same (lin_reg hk.reg hf.reg.x) (lin_x hk.reg hf.reg),
    (hr.2.2.add (hv.2.2.mul h)).of_same (lin_reg hk.reg hf.reg.y) (lin_y hk.reg hf.reg)⟩

theorem upgrade (ha : 0 < a) (hp : Positive δ a V) (h : Depth δ n F)
    (hv : Depth δ (n+1) V) (hr : Depth δ (n+1) (lin V F)) : Depth δ (n+1) F := by
  induction n generalizing F with
  | zero =>
    obtain ⟨hx,hy⟩ := linear_derivatives h hv hr
    have hl := hr.base.add (hv.base.mul h.base)
    rw [lin,sub_add_cancel] at hl
    exact ⟨h,solve_lin ha hp hv.base hx.base h.base.reg.x
      (fun _ he hd => (gradient h.base hl he hd).1),
      solve_lin ha hp hv.base hy.base h.base.reg.y (fun _ he hd => (gradient h.base hl he hd).2)⟩
  | succ n ih =>
    obtain ⟨hx,hy⟩ := linear_derivatives h hv hr
    exact ⟨h,ih h.2.1 hv.1 hx,ih h.2.2 hv.1 hy⟩

end Tangential.Wall.Jet
