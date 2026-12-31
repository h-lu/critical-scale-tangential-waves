module
public import Proofs.Certificate.Polynomial
public import Proofs.Certificate.Enclosure

/-! Meaning of the integer operator acting on the normal and angular
Fourier coefficients. The potential has a separate quadratic term. -/
@[expose] public noncomputable section
namespace Tangential.Certificate.Grid
open Real
variable {z : Grid} {u : Tables}

def Fits (z : Grid) (u : Tables) := 32 ≤ z.m ∧ ∀ i : ℕ, (u[i]?.getD []).length ≤ z.n+1
def row (z : Grid) (u : Tables) (f : ℕ → ℕ → ℤ) (i : ℕ) := eval z.m (u[i]?.getD []) f
def coeff (z : Grid) (u : Tables) (f : ℕ → ℕ → ℤ) (x : Pt) (i : ℕ) := z.row u f i x
def flat (x : Pt) := 2 * eval 32 Upper.data unit x + ((9*D:ℤ):ℝ)

lemma flat_eq (x : Pt) : flat x + 9*D*x.1^2 = 2*D*Upper.val x.1 := by
  rw [flat,Upper.eq₀,Upper.val]
  push_cast
  rw [D_cast]
  ring

lemma Fits.tab (h : z.Fits u) (f : ℕ → ℕ → ℤ) (i : ℕ) :
    Enc bits z.stride z.offset z.m (z.tab u f i) (z.row u f i) :=
  eval_enc _ _ _ _ _ _ (h.2 i)

lemma Fits.upper (h : z.Fits u) : Enc bits z.stride z.offset z.m z.upper flat := by
  have ha := ((eval_enc bits z.stride 32 0 Upper.data unit (by decide)).times 2).pad
    (z.offset-32) (z.m-32)
  have hm := h.1
  have hN : 32 ≤ z.offset := hm.trans (Nat.le_add_right _ _)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le hN,Nat.add_sub_of_le hm] at ha
  have he := ha.add (Enc.const bits z.stride z.offset z.m (9*D))
  rw [Int.cast_ofNat] at he
  exact he

def op (z : Grid) (u : Tables) (lam : ℕ → ℤ) (i : ℕ) : Field :=
  fun x => Q*z.row u normal i x + con (fun j => (lam j:ℝ)) (z.coeff u angle x) i +
    flat x*z.row u unit i x

lemma Fits.operator (h : z.Fits u) (lam : ℕ → ℤ) (i : ℕ) :
    Enc bits z.stride (z.offset+z.offset) (z.m+z.m) (z.operator u lam i) (z.op u lam i) := by
  have hv := ((h.tab normal i).times Q).add (Enc.mix lam (h.tab angle) i)
  exact (hv.pad z.offset z.m).add (h.upper.mul (h.tab unit i))

def quadratic (f : Field) : Field := fun x => (9*D:ℝ) * f x

lemma enc_pow {v : Tape} {f : Field} (h : Enc bits z.stride z.offset z.m v f) :
    Enc bits z.stride (z.offset+z.offset) (z.m+z.m) (z.powTerm v) (quadratic f) := by
  have he := (h.times (9*D)).pad z.offset z.m
  rw [Int.cast_mul,Int.cast_ofNat] at he
  exact he

def nonlinear (z : Grid) (u : Tables) (lam : ℕ → ℤ) (i : ℕ) : Field :=
  fun x => z.op u lam i x - con (z.coeff u unit x) (z.coeff u unit x) i

lemma Fits.nonlinear (h : z.Fits u) (lam : ℕ → ℤ) (i : ℕ) :
    Enc bits z.stride (z.offset+z.offset) (z.m+z.m) (z.minus u lam i).a
      (z.nonlinear u lam i) := by
  have he := (h.operator lam i).add ((Enc.conv (h.tab unit) (h.tab unit) i).times (-1))
  rw [Int.cast_neg,Int.cast_one,neg_one_smul] at he
  exact he

def remainder (z : Grid) (u : Tables) (lam : ℕ → ℤ) (i : ℕ) : Field :=
  fun x => z.nonlinear u lam i x + x.1^2 * quadratic (z.row u unit i) x

lemma Fits.cont (h : z.Fits u) (lam : ℕ → ℤ) (i : ℕ) :
    Continuous (z.remainder u lam i) :=
  (h.nonlinear lam i).continuous.add ((continuous_fst.pow 2).mul
    (enc_pow (h.tab unit i)).continuous)

theorem Fits.test (h : z.Fits u) (lam : ℕ → ℤ) (i : ℕ) {B : ℤ}
    (ht : z.test (z.minus u lam i) B = true) :
    (M:ℝ)*avg (fun x => z.remainder u lam i x ^ 2) ≤ B := by
  have hh := Triple.sound (x:=z.minus u lam i) (h.nonlinear lam i) (enc_pow (h.tab unit i))
    Enc.zero ht
  simpa only [remainder,Pi.zero_apply,mul_zero,add_zero] using hh

end Tangential.Certificate.Grid
