module
public import Proofs.Window.Continuous

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace Pointwise

variable {n m : ℕ} {u v : V} {f g : M} {a : SupField}

lemma Reg.down (h : Reg n f) (hm : m ≤ n) : Reg m f := ContDiff.of_le h (by exact_mod_cast hm)
lemma High.down (h : High n u) (hm : m ≤ n) : High m u := ContDiff.of_le h (by exact_mod_cast hm)
lemma Reg.add (h : Reg n f) (k : Reg n g) : Reg n (f+g) := by
  unfold Reg
  simp_rw [map_add]
  exact ContDiff.add h k
lemma Reg.sub (h : Reg n f) (k : Reg n g) : Reg n (f-g) := by
  unfold Reg
  simp_rw [map_sub]
  exact ContDiff.sub h k
lemma Reg.mult (h : Reg n f) (k : ContDiff ℝ (↑n) (move a)) : Reg n (Wall.mult a f) := by
  unfold Reg
  simp_rw [T_mult]
  exact (Wall.mult.contDiff.comp k).clm_apply h
lemma Reg.der (h : Reg n g) (hd : Der f g) : Reg (n+1) f := by
  unfold Reg
  rw [Nat.cast_succ,contDiff_succ_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt,by simp,?_⟩
  rw [show deriv (fun t => T t f) = fun t => T t g from funext fun t => (hd t).deriv]
  exact h
lemma High.mass (h : High n u) : Reg n (j u) := by
  simpa only [Function.comp_def,j_shift,Reg] using j.contDiff.comp h
lemma High.horiz (h : High n u) : Reg n (x u) := by
  simpa only [Function.comp_def,x_shift,Reg] using x.contDiff.comp h
lemma High.vert (h : High n u) : Reg n (y u) := by
  simpa only [Function.comp_def,y_shift,Reg] using y.contDiff.comp h
lemma High.extra (h : High n u) : Reg (n+1) (j u) := h.horiz.der (der_val u)

def diff (u : V) := deriv (fun t => liftT t u) 0

lemma High.j_deriv (h : High (n+1) u) (t : ℝ) :
    j (deriv (fun s => liftT s u) t) = T t (x u) := by
  have hd := (ContDiff.differentiable h (by simp) t).hasDerivAt
  have he := j.hasFDerivAt.comp_hasDerivAt t hd
  simp only [Function.comp_def,j_shift] at he
  exact he.unique (der_val u t)

lemma High.j_diff (h : High (n+1) u) : j (diff u) = x u :=
  (h.j_deriv 0).trans (T_zero _)

lemma High.deriv (h : High (n+1) u) :
    _root_.deriv (fun s => liftT s u) = fun t => liftT t (diff u) := by
  funext t
  apply J_injective opened
  rw [h.j_deriv,j_shift,h.j_diff]

lemma High.high_diff (h : High (n+1) u) : High n (diff u) := by
  unfold High at *
  rw [Nat.cast_succ,contDiff_succ_iff_deriv] at h
  have hn : High (n+1) u := by unfold High; rwa [Nat.cast_succ,contDiff_succ_iff_deriv]
  rw [← hn.deriv]; exact h.2.2

lemma High.weak (h : High (n+1) u) :
    W opened (1,0) (j u) (x u) ∧ W opened (0,1) (j u) (y u) ∧
      W opened (0,1) (x u) (y (diff u)) := by
  refine ⟨((weak_iff opened).mp (represents u).form.1).1,
    ((weak_iff opened).mp (represents u).form.1).2,?_⟩
  rw [← h.j_diff]
  exact ((weak_iff opened).mp (represents (diff u)).form.1).2

def read (u : V) := view (j u) (y u) (x u) (y (diff u))
lemma High.read (h : High (n+1) u) : ⇑(j u) =ᵐ[μ D] (Flat.read u : Field) :=
  view_ae h.weak.1 h.weak.2.1 h.weak.2.2

end Tangential.Wall.Flat
