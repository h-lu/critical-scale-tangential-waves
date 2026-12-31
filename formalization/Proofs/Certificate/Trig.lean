module
public import Proofs.Certificate.Upper
public import Proofs.Certificate.Quadratic

/-! Differentiation in the normal coordinate and evaluation at the
cut. The row and the derivative use the identical digit decoder. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real
open scoped ContDiff

def sine (i : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 0
  | m+1,x,u => -(i:ℝ) * (entry x:ℝ) * sin (i*u) + sine (i+1) m (rest x) u

lemma line_smooth (f : ℕ → ℤ) (i m x : ℕ) : ContDiff ℝ ∞ (line f i m x) := by
  induction m generalizing i x with
  | zero => exact contDiff_const
  | succ m ih =>
    change ContDiff ℝ ∞ (fun u : ℝ =>
      (f i:ℝ) * (entry x:ℝ) * cos (i*u) + line f (i+1) m (rest x) u)
    exact ContDiff.add (by fun_prop) (ih ..)

lemma line_edge (f : ℕ → ℤ) (i m x : ℕ) : line f i m x π = edge f i m x := by
  induction m generalizing i x with
  | zero => simp [line,edge]
  | succ m ih =>
    rw [line,edge,ih,cos_nat_mul_pi]
    push_cast
    ring

lemma sine_zero (i m x : ℕ) : sine i m x 0 = 0 := by
  induction m generalizing i x <;> simp [sine, *]

lemma sine_edge (i m x : ℕ) : sine i m x π = 0 := by
  induction m generalizing i x <;> simp [sine,sin_nat_mul_pi, *]

lemma line_D (i m x : ℕ) (u : ℝ) :
    HasDerivAt (line (unit 0) i m x) (sine i m x u) u := by
  induction m generalizing i x with
  | zero => exact hasDerivAt_const _ 0
  | succ m ih =>
    have h := (((hasDerivAt_id' u).const_mul (i:ℝ)).cos.const_mul
      ((unit 0 i:ℝ) * (entry x:ℝ))).add (ih (i+1) (rest x))
    rw [sine]
    convert h using 1
    · rfl
    simp [unit]
    ring

lemma sine_D (i m x : ℕ) (u : ℝ) :
    HasDerivAt (sine i m x) (-line (normal 0) i m x u) u := by
  induction m generalizing i x with
  | zero => rw [line,neg_zero]; exact hasDerivAt_const _ 0
  | succ m ih =>
    have h := (((hasDerivAt_id' u).const_mul (i:ℝ)).sin.const_mul
      (-(i:ℝ) * (entry x:ℝ))).add (ih (i+1) (rest x))
    rw [line]
    convert h using 1
    · rfl
    simp [normal]
    ring

def eval (m : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) : Field :=
  fun p => re (rows m f 0 l) (π*p.1) p.2

lemma eval_one (m x : ℕ) (f : ℕ → ℕ → ℤ) (p : Pt) :
    eval m [x] f p = 4 * line (f 0) 0 m x (π*p.1) := by
  rw [eval,re_rows]
  simp [rows,re]

lemma eval_bound (m : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) (p : Pt) :
    |eval m l f p| ≤ (tableWeight m f 0 l:ℝ) := rows_bound ..

lemma eval_enc (b s m n : ℕ) (l : Table) (f : ℕ → ℕ → ℤ) (hl : l.length ≤ n+1) :
    Enc b s (m+s*n) m (.tab b s m n f l) (eval m l f) := Enc.tab b s m f hl

end Tangential.Certificate
