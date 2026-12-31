module
public import Proofs.Certificate.Carry

/-!
The padded row construction follows the separation argument of
OpenAI Math, lean/OAI/LinearAlgebra/FiniteFourier/ConvolutionJet.lean,
jetDigitSum_eq and jetPack_product_coeff, revision
231fff3d84657fd4e36282e32c099d048bbe6b68. Apache 2.0, see
licenses/OpenAI-Math-LICENSE. Here both frequency coordinates and
the coefficients can be negative. Only an offset exponent is a natural.
-/
@[expose] public section
namespace Tangential.Certificate
variable {s n m r t b : ℕ} {x y : Series} {a d : Atom}

def Fits (s n r : ℕ) (x : Series) :=
  ∀ a ∈ x, 0 ≤ (n:ℤ)+a.i+s*a.j ∧ |a.i| ≤ (r:ℤ)

lemma fits_append : Fits s n r (x++y) ↔ Fits s n r x ∧ Fits s n r y := by
  simp [Fits,or_imp,forall_and]
  tauto

lemma fits_cons : Fits s n r (a :: x) ↔
    (0 ≤ (n:ℤ)+a.i+s*a.j ∧ |a.i| ≤ (r:ℤ)) ∧ Fits s n r x := by
  simp [Fits]

lemma Fits.prod (h : Fits s n r x) (g : Fits s m t y) :
    Fits s (n+m) (r+t) (product x y) := by
  intro e he
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  simp only [Atom.mul,Nat.cast_add,mul_add]
  exact ⟨by linarith only [(h a ha).1,(g d hd).1],
    (abs_add_le ..).trans (add_le_add (h a ha).2 (g d hd).2)⟩

lemma pack_append (b s n : ℕ) (x y : Series) :
    pack b s n (x++y) = pack b s n x + pack b s n y := by
  induction x with
  | nil => simp [pack]
  | cons a x ih => simp only [List.cons_append,pack,ih,add_assoc]

lemma weight_append (x y : Series) : weight (x++y) = weight x + weight y := by
  induction x with
  | nil => simp [weight]
  | cons a x ih => simp only [List.cons_append,weight,ih,add_assoc]

lemma weight_product (x y : Series) : weight (product x y) = weight x * weight y := by
  have hm (a : Atom) : weight (y.map a.mul) = a.v.natAbs * weight y := by
    induction y with
    | nil => simp [weight]
    | cons d y ih => simp only [List.map_cons,weight,ih,Atom.mul,Int.natAbs_mul,mul_add]
  induction x with
  | nil => simp [product,weight]
  | cons a x ih =>
    change weight (y.map a.mul ++ product x y) = _
    rw [weight_append,hm,ih,weight,add_mul]

lemma offset_add (h : 0 ≤ (n:ℤ)+a.i+s*a.j) (g : 0 ≤ (m:ℤ)+d.i+s*d.j) :
    offset s (n+m) (a.mul d) = offset s n a + offset s m d := by
  simp only [offset,Atom.mul,Int.ofNat_eq_natCast,Nat.cast_add,mul_add]
  omega

lemma Fits.pack_row (h : 0 ≤ (n:ℤ)+a.i+s*a.j) (g : Fits s m t y) (b : ℕ) :
    pack b s (n+m) (y.map a.mul) = (a.v * digits b (offset s n a)) * pack b s m y := by
  induction y with
  | nil => simp [pack]
  | cons d y ih =>
    obtain ⟨hd,hy⟩ := fits_cons.mp g
    rw [List.map_cons,pack,ih hy,offset_add h hd.1,digits_add,pack]
    simp only [Atom.mul]
    ring

lemma Fits.pack_product (h : Fits s n r x) (g : Fits s m t y) (b : ℕ) :
    pack b s (n+m) (product x y) = pack b s n x * pack b s m y := by
  induction x with
  | nil => simp [product,pack]
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := fits_cons.mp h
    change pack b s (n+m) (y.map a.mul ++ product x y) = _
    rw [pack_append,Fits.pack_row ha.1 g,ih hx,pack,add_mul]

lemma separate {i j : ℤ} (h : 0 ≤ (n:ℤ)+a.i+s*a.j)
    (g : 0 ≤ (n:ℤ)+i+s*j) (ha : |a.i-i| < (s:ℤ)) :
    offset s n a = ((n:ℤ)+i+s*j).toNat ↔ a.i = i ∧ a.j = j := by
  constructor
  · intro he
    have hh := congrArg (fun t : ℕ => (t:ℤ)) he
    simp only [offset,Int.ofNat_eq_natCast,Int.toNat_of_nonneg h,Int.toNat_of_nonneg g] at hh
    have he' : a.i-i = (s:ℤ)*(j-a.j) := by linarith
    rw [he',abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at ha
    have hj : a.j = j := by
      by_contra hn
      have ht : (1:ℤ) ≤ |j-a.j| := by
        have hne := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
        omega
      exact ha.not_ge (le_mul_of_one_le_right (by positivity) ht)
    exact ⟨by rw [hj] at hh; linarith,hj⟩
  rintro ⟨hi,hj⟩
  simp only [offset,Int.ofNat_eq_natCast,hi,hj]

lemma Fits.carries (h : Fits s n r x) {i j : ℤ} (g : 0 ≤ (n:ℤ)+i+s*j)
    (hr : (r:ℤ)+|i| < s) (b : ℕ) :
    Carries b ((n:ℤ)+i+s*j).toNat (pack b s n x) (coeff i j x) (weight x) := by
  induction x with
  | nil => simp only [pack,weight,coeff,Nat.cast_zero]; exact Carries.zero ..
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := fits_cons.mp h
    have hm := separate ha.1 g ((abs_sub ..).trans_lt ((add_le_add_left ha.2 _).trans_lt hr))
    have hc := Carries.term a.v b (offset s n a) ((n:ℤ)+i+s*j).toNat
    simp only [hm] at hc
    simp only [pack,coeff,weight,Bool.and_eq_true,beq_iff_eq,Nat.cast_add,Int.natCast_natAbs]
    exact hc.add (ih hx)

lemma Fits.digit (h : Fits s n r x) {i j : ℤ} (g : 0 ≤ (n:ℤ)+i+s*j)
    (hr : (r:ℤ)+|i| < s) (hw : 2*(weight x:ℤ) < digits b 1) :
    digit b ((n:ℤ)+i+s*j).toNat (pack b s n x) = coeff i j x :=
  (h.carries g hr _).read hw

end Tangential.Certificate
