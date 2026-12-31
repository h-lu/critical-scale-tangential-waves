module
public import Proofs.Certificate.Fourier

/-! Cosine expansion of a row, with both axis cases included in
the same integer convention. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real

def line (f : ℕ → ℤ) (i : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0,_,_ => 0
  | m+1,x,u => (f i:ℝ) * (entry x:ℝ) * cos (i*u) + line f (i+1) m (rest x) u

lemma re_lift (f : ℕ → ℤ) (m x i : ℕ) (j : ℤ) (u v : ℝ) :
    re (liftRow j (row f i m x)) u v = 2 * line f i m x u * cos (j*v) := by
  induction m generalizing i x with
  | zero => simp [row,liftRow,re,line]
  | succ m ih =>
    simp only [row,liftRow,List.map_cons,re,line,phase,Int.ofNat_eq_natCast,
      Int.cast_mul,Int.cast_neg,Int.cast_natCast,neg_mul,cos_add,sin_neg,cos_neg]
    unfold liftRow at ih
    rw [ih]
    ring

lemma im_lift (f : ℕ → ℤ) (m x i : ℕ) (j : ℤ) (u v : ℝ) :
    im (liftRow j (row f i m x)) u v = 2 * line f i m x u * sin (j*v) := by
  induction m generalizing i x with
  | zero => simp [row,liftRow,im,line]
  | succ m ih =>
    simp only [row,liftRow,List.map_cons,im,line,phase,Int.ofNat_eq_natCast,
      Int.cast_mul,Int.cast_neg,Int.cast_natCast,neg_mul,sin_add,sin_neg,cos_neg]
    unfold liftRow at ih
    rw [ih]
    ring

lemma rows_sym (m : ℕ) (f : ℕ → ℕ → ℤ) (j : ℕ) (l : Table) : Sym (rows m f j l) := by
  intro u v
  induction l generalizing j with
  | nil => rfl
  | cons x l ih =>
    rw [rows,im_append,im_append,im_lift,im_lift,ih]
    simp only [Int.ofNat_eq_natCast,Int.cast_neg,neg_mul,sin_neg]
    ring

lemma re_rows (m : ℕ) (f : ℕ → ℕ → ℤ) (j x : ℕ) (l : Table) (u v : ℝ) :
    re (rows m f j (x::l)) u v = 4 * line (f j) 0 m x u * cos (j*v) +
      re (rows m f (j+1) l) u v := by
  rw [rows,re_append,re_append,re_lift,re_lift]
  simp only [Int.ofNat_eq_natCast,Int.cast_neg,Int.cast_natCast,neg_mul,cos_neg]
  ring

lemma rows_bound (m : ℕ) (f : ℕ → ℕ → ℤ) (j : ℕ) (l : Table) (u v : ℝ) :
    |re (rows m f j l) u v| ≤ (tableWeight m f j l:ℝ) := by
  rw [← rows_weight]
  exact re_bound ..

end Tangential.Certificate
