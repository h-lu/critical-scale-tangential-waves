module
public import Proofs.Certificate.RowProof

/-! The real and imaginary parts of the finite exponential sum.
Tables use both signs in both frequencies, so only the real part
survives after a sum over a row and its reflection. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real
variable {x y : Series}

def phase (a : Atom) (u v : ℝ) := (a.i:ℝ)*u+(a.j:ℝ)*v

def re : Series → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a::l,u,v => a.v * cos (phase a u v) + re l u v
def im : Series → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a::l,u,v => a.v * sin (phase a u v) + im l u v

def Sym (x : Series) := ∀ u v, im x u v = 0

lemma re_append (x y : Series) (u v : ℝ) :
    re (x++y) u v = re x u v + re y u v := by
  induction x with
  | nil => simp [re]
  | cons a x ih => simp only [List.cons_append,re,ih,add_assoc]

lemma im_append (x y : Series) (u v : ℝ) :
    im (x++y) u v = im x u v + im y u v := by
  induction x with
  | nil => simp [im]
  | cons a x ih => simp only [List.cons_append,im,ih,add_assoc]

lemma re_bound (x : Series) (u v : ℝ) : |re x u v| ≤ (weight x:ℝ) := by
  induction x with
  | nil => simp [re,weight]
  | cons a x ih =>
    rw [re,weight,Nat.cast_add,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (abs_add_le ..).trans (add_le_add (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) ih)

lemma phase_mul (a d : Atom) (u v : ℝ) :
    phase (a.mul d) u v = phase a u v + phase d u v := by
  simp only [phase,Atom.mul,Int.cast_add]
  ring

lemma re_mul_atom (a : Atom) (x : Series) (u v : ℝ) :
    re (x.map a.mul) u v =
    a.v * cos (phase a u v) * re x u v - a.v * sin (phase a u v) * im x u v := by
  induction x with
  | nil => simp [re,im]
  | cons d x ih =>
    rw [List.map_cons,re,phase_mul,cos_add,ih,re,im]
    simp only [Atom.mul,Int.cast_mul]
    ring

lemma im_mul_atom (a : Atom) (x : Series) (u v : ℝ) :
    im (x.map a.mul) u v =
    a.v * sin (phase a u v) * re x u v + a.v * cos (phase a u v) * im x u v := by
  induction x with
  | nil => simp [re,im]
  | cons d x ih =>
    rw [List.map_cons,im,phase_mul,sin_add,ih,re,im]
    simp only [Atom.mul,Int.cast_mul]
    ring

lemma re_product (h : Sym y) (x : Series) (u v : ℝ) :
    re (product x y) u v = re x u v * re y u v := by
  induction x with
  | nil => simp [product,re]
  | cons a x ih =>
    change re (y.map a.mul ++ product x y) _ _ = _
    rw [re_append,re_mul_atom,ih,re,h,mul_zero,sub_zero,add_mul]

lemma im_product (h : Sym y) (x : Series) (u v : ℝ) :
    im (product x y) u v = im x u v * re y u v := by
  induction x with
  | nil => simp [product,im]
  | cons a x ih =>
    change im (y.map a.mul ++ product x y) _ _ = _
    rw [im_append,im_mul_atom,ih,im,h,mul_zero,add_zero,add_mul]

lemma Sym.mul (h : Sym x) (g : Sym y) : Sym (product x y) := by
  intro u v
  rw [im_product g,h,zero_mul]
lemma Sym.add (h : Sym x) (g : Sym y) : Sym (x++y) := by
  intro u v
  rw [im_append,h,g,add_zero]

lemma re_scale (m : ℤ) (x : Series) (u v : ℝ) :
    re (scale m x) u v = m * re x u v := by
  induction x with
  | nil => simp [scale,re]
  | cons a x ih =>
    change re ({a with v:=m*a.v} :: scale m x) u v = _
    rw [re,ih,re]
    simp only [phase,Int.cast_mul]
    ring

lemma im_scale (m : ℤ) (x : Series) (u v : ℝ) :
    im (scale m x) u v = m * im x u v := by
  induction x with
  | nil => simp [scale,im]
  | cons a x ih =>
    change im ({a with v:=m*a.v} :: scale m x) u v = _
    rw [im,ih,im]
    simp only [phase,Int.cast_mul]
    ring

lemma Sym.scale (h : Sym x) (m : ℤ) : Sym (scale m x) := by
  intro u v
  rw [im_scale,h,mul_zero]

end Tangential.Certificate
