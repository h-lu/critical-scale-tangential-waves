module
public import Proofs.Jet.Interior

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

def Depth (δ : ℝ) : ℕ → Family → Prop
  | 0,F => Full δ F
  | n+1,F => Depth δ n F ∧ Depth δ n (X F) ∧ Depth δ n (Y F)

variable {δ : ℝ} {F G : Family} {n : ℕ}

namespace Depth

lemma base (h : Depth δ n F) : Full δ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma of_same (h : Depth δ n G) (hf : Reg F) (he : Same δ F G) : Depth δ n F := by
  induction n generalizing F G with
  | zero => exact h.base.of_same hf he
  | succ n ih => exact ⟨ih h.1 hf he,ih h.2.1 hf.x he.x,ih h.2.2 hf.y he.y⟩

lemma zero (δ : ℝ) (n : ℕ) : Depth δ n 0 := by
  induction n with
  | zero => exact ⟨Eventually.of_forall (fun _ _ => contDiff_const),fun _ _ _ _ => Expands.zero⟩
  | succ n ih =>
    have hx : X 0 = 0 := by funext t y z; simp [X,dx]
    have hy : Y 0 = 0 := by funext t y z; simp [Y,dy]
    exact ⟨ih,hx.symm ▸ ih,hy.symm ▸ ih⟩

lemma add (h : Depth δ n F) (k : Depth δ n G) : Depth δ n (F+G) := by
  induction n generalizing F G with
  | zero => exact h.base.add k.base
  | succ n ih =>
    have hs := h.base.reg.add k.base.reg
    refine ⟨ih h.1 k.1,(ih h.2.1 k.2.1).of_same hs.x (Same.of_eq ?_),
      (ih h.2.2 k.2.2).of_same hs.y (Same.of_eq ?_)⟩
    · filter_upwards [h.base.reg,k.base.reg] with t ht kt y
      exact dx_add ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))
    filter_upwards [h.base.reg,k.base.reg] with t ht kt y
    exact dy_add ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))

lemma sub (h : Depth δ n F) (k : Depth δ n G) : Depth δ n (F-G) := by
  induction n generalizing F G with
  | zero => exact h.base.sub k.base
  | succ n ih =>
    have hs := h.base.reg.sub k.base.reg
    refine ⟨ih h.1 k.1,(ih h.2.1 k.2.1).of_same hs.x (Same.of_eq ?_),
      (ih h.2.2 k.2.2).of_same hs.y (Same.of_eq ?_)⟩
    · filter_upwards [h.base.reg,k.base.reg] with t ht kt y
      exact dx_sub ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))
    filter_upwards [h.base.reg,k.base.reg] with t ht kt y
    exact dy_sub ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))

lemma mul (h : Depth δ n F) (k : Depth δ n G) : Depth δ n (F*G) := by
  induction n generalizing F G with
  | zero => exact h.base.mul k.base
  | succ n ih =>
    have hs := h.base.reg.mul k.base.reg
    refine ⟨ih h.1 k.1,((ih h.2.1 k.1).add (ih h.1 k.2.1)).of_same hs.x (Same.of_eq ?_),
      ((ih h.2.2 k.1).add (ih h.1 k.2.2)).of_same hs.y (Same.of_eq ?_)⟩
    · filter_upwards [h.base.reg,k.base.reg] with t ht kt y
      exact dx_mul ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))
    filter_upwards [h.base.reg,k.base.reg] with t ht kt y
    exact dy_mul ((ht y).differentiable (by simp)) ((kt y).differentiable (by simp))

end Depth

end Tangential.Wall.Jet
