module
public import Proofs.Flat.Form

/-! The solution of a flat graph equation gains a horizontal
derivative on the ordinary load. For a divergence load it preserves
the order. Translation differentiates the coefficients in the
operator norm while the loads are differentiated in mass. -/
@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {a : SupField} {u : V} {f g k : M} {n : ℕ}

def Reg (n : ℕ) (u : M) := ContDiff ℝ n (fun t => T t u)
def High (n : ℕ) (u : V) := ContDiff ℝ n (fun t => liftT t u)

lemma reg_zero (f : M) : Reg 0 f := by simpa [Reg] using T_cont f

lemma load_reg (hf : Reg n f) : ContDiff ℝ (↑n+1) (fun t => dual j (T t f)) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun t => (load_deriv f t).differentiableAt,by simp,?_⟩
  rw [show deriv (fun t => dual j (T t f)) = fun t => -dual x (T t f) from
    funext fun t => (load_deriv f t).deriv]
  exact ((dual x).contDiff.comp hf).neg

lemma tangent_shift (a : SupField) (t : ℝ) (u : V) :
    tangent (move a t) (liftT t u) = T t (tangent a u) := by
  rw [tangent_apply,x_shift,y_shift,tangent_apply,map_sub,T_mult]

def Problem (a : SupField) (u : V) (f g k : M) :=
  ∀ v : V, ⟪form a u,v⟫ = ⟪f,j v⟫ + ⟪g,x v⟫ + ⟪k,y v⟫

lemma Problem.translate (h : Problem a u f g k) (t : ℝ) :
    Problem (move a t) (liftT t u) (T t f) (T t g) (T t k) := by
  intro v
  have ht := h (liftT (-t) v)
  rw [form_pair,j_shift,x_shift,y_shift,tangent_apply a (liftT _ _),x_shift,y_shift] at ht
  rw [form_pair,j_shift,tangent_shift,y_shift,adj,adj,adj,adj,adj,adj]
  have he : T (-t) (tangent (move a t) v) = x (liftT (-t) v)-mult a (y (liftT (-t) v)) := by
    rw [tangent_apply,map_sub,T_mult,x_shift,y_shift]
    have hm : move (move a t) (-t) = a := BoundedContinuousFunction.ext fun p => by
      simp [move_apply]
    rw [hm]
  rw [he,x_shift,y_shift]
  exact ht

lemma Problem.gain (h : Problem a u f g k) (ha : ContDiff ℝ ∞ (move a))
    (hf : Reg n f) (hg : Reg (n+1) g) (hk : Reg (n+1) k) : High (n+1) u := by
  have he : (fun t => liftT t u) = fun t => (form (move a t)).inverse
      (dual j (T t f) + dual x (T t g) + dual y (T t k)) := by
    funext t
    symm
    apply (invertible _).inverse_apply_eq.mpr
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left,inner_add_left,dual_apply,dual_apply,dual_apply,h.translate t v]
  unfold High
  rw [he]
  exact ((form_inverse.comp ha).of_le (by simp)).clm_apply
    (((by simpa only [Nat.cast_succ] using load_reg hf : ContDiff ℝ (↑(n+1 : ℕ))
      (fun t => dual j (T t f))).add ((dual x).contDiff.comp hg)).add ((dual y).contDiff.comp hk))

end Tangential.Wall.Flat
