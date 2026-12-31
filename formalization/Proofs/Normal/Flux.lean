module
public import Proofs.Window.Move

@[expose] public noncomputable section
namespace Tangential.Wall.Flat
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {u : V} {f g k r : M} {a : SupField}

def R (f : M) := ∀ n : ℕ, Reg n f
def Rich (u : V) := ∀ n : ℕ, High n u
def Xd (f : M) := deriv (fun s => T s f) 0

lemma R.der (h : R f) : Der f (Xd f) :=
  der_of_weak (weak_of_deriv ((ContDiff.differentiable (h 1) (by simp) 0).hasDerivAt))

lemma R.more (h : R f) : R (Xd f) := by
  intro n
  have hh := h (n+1)
  unfold Reg at *
  rw [Nat.cast_succ,contDiff_succ_iff_deriv] at hh
  rw [show (fun t => T t (Xd f)) = deriv (fun t => T t f) from
    funext fun t => (h.der t).deriv.symm]
  exact hh.2.2
lemma R.sub (h : R f) (k : R g) : R (f-g) := fun n => (h n).sub (k n)
lemma R.mult (h : R f) (ha : ContDiff ℝ ∞ (move a)) : R (Wall.mult a f) :=
  fun n => (h n).mult (ha.of_le (by simp))
lemma Rich.horiz (h : Rich u) : R (x u) := fun n => (h n).horiz
lemma Rich.vert (h : Rich u) : R (y u) := fun n => (h n).vert
lemma Rich.mass (h : Rich u) : R (j u) := fun n => (h n).mass
lemma Rich.tangent (h : Rich u) (ha : ContDiff ℝ ∞ (move a)) : R (Flat.tangent a u) :=
  h.horiz.sub (h.vert.mult ha)

/-- The derivative paired against all graph elements encodes the
trace condition as well as the distributional identity. -/
def ZeroFlux (f r : M) := ∀ v : V, ⟪f,y v⟫ = -⟪r,j v⟫

lemma ZeroFlux.shift (h : ZeroFlux f r) (s : ℝ) : ZeroFlux (T s f) (T s r) := by
  intro v
  rw [adj,adj,← y_shift,← j_shift]
  exact h _

lemma ZeroFlux.diff (h : ZeroFlux f r) (hf : R f) (hr : R r) :
    ZeroFlux (Xd f) (Xd r) := by
  intro v
  have hd := hf.der.zero.inner (𝕜:=ℝ) (hasDerivAt_const (0:ℝ) (y v))
  have he := (hr.der.zero.inner (𝕜:=ℝ) (hasDerivAt_const (0:ℝ) (j v))).neg
  simp only [inner_zero_right,zero_add,h.shift _ v] at hd he
  exact hd.unique he

lemma ZeroFlux.weak (h : ZeroFlux f r) : W opened (0,1) f r := by
  apply (w_iff opened (loc (Lp.memLp f)) (loc (Lp.memLp r))).mpr
  intro φ ht
  obtain ⟨v,hv⟩ := encode (test_form opened ⟨φ,ht⟩)
  have he := h v
  rw [inner_eq EventuallyEq.rfl hv.y,inner_eq EventuallyEq.rfl hv.val] at he
  simp only [← dy_eq (ht.1.differentiable (by simp) _)]
  exact neg_eq_iff_eq_neg.mp he.symm

def normal (a : SupField) (u : V) (k : M) := y u - mult a (tangent a u) - k
def source (a : SupField) (u : V) (f g : M) := j u - f - Xd (tangent a u-g)

lemma Problem.flux (h : Problem a u f g k) (hr : R (tangent a u-g)) :
    ZeroFlux (normal a u k) (source a u f g) := by
  intro v
  have hp := h v
  have hi := hr.der.ibp (der_val v)
  rw [form_pair,tangent_apply a v,inner_sub_right,← mult_pair] at hp
  rw [inner_sub_left] at hi
  simp only [normal,source,inner_sub_left]
  linarith only [hp,hi]

end Tangential.Wall.Flat
