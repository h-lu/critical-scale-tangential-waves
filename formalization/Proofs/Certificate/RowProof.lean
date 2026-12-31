module
public import Proofs.Certificate.Pack
public import Proofs.Certificate.Rows

/-! A row of signed normal frequencies is evaluated once. The same
integer describes its two translates in the angular direction. -/
public section
namespace Tangential.Certificate
variable {b s m n r i j : ℕ} {u : ℕ} {x : Series} {l : Table}

lemma row_fits (s : ℕ) (f : ℕ → ℤ) (u : ℕ) (hi : i+r ≤ m) :
    Fits s m m (row f i r u) ∧ ∀ a ∈ row f i r u, a.j = 0 := by
  induction r generalizing i u with
  | zero => simp [Fits,row]
  | succ r ih =>
    have hh := ih (i:=i+1) (u:=rest u) (by omega)
    rw [row,fits_cons,fits_cons]
    simp only [List.mem_cons,forall_eq_or_imp,Int.ofNat_eq_natCast,mul_zero,add_zero,
      abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
    exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,hh.1⟩,trivial,trivial,hh.2⟩

lemma row_pack (b s : ℕ) (f : ℕ → ℤ) (u : ℕ) (hi : i+r ≤ m) :
    pack b s m (row f i r u) = rowCode b m f i r u := by
  induction r generalizing i u with
  | zero => rfl
  | succ r ih =>
    rw [row,rowCode,pack,pack,ih _ (by omega)]
    have hl : ((m:ℤ)+ -(i:ℤ)).toNat = m-i := by omega
    have hr : ((m:ℤ)+(i:ℤ)).toNat = m+i := by omega
    simp only [offset,Int.ofNat_eq_natCast,mul_zero,add_zero,hl,hr,mul_add,add_assoc]

lemma row_weight (f : ℕ → ℤ) (u : ℕ) :
    weight (row f i r u) = 2 * rowWeight f i r u := by
  induction r generalizing i u with
  | zero => rfl
  | succ r ih =>
    rw [row,rowWeight,weight,weight,ih]
    dsimp only
    omega

lemma lift_weight (j : ℤ) (x : Series) : weight (liftRow j x) = weight x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (a.v.natAbs + ·) ih

lemma lift_pack (h : Fits s m m x) (hz : ∀ a ∈ x, a.j = 0) {t : ℤ} {k : ℕ}
    (hk : (n:ℤ)+t = k) (b : ℕ) :
    Fits s (m+s*n) m (liftRow t x) ∧
    pack b s (m+s*n) (liftRow t x) = pack b s m x * digits b (s*k) := by
  induction x with
  | nil => simp [Fits,liftRow,pack]
  | cons a x ih =>
    obtain ⟨ha,hx⟩ := fits_cons.mp h
    have he := hz a (List.mem_cons_self ..)
    obtain ⟨hf,hp⟩ := ih hx (fun d hd => hz d (List.mem_cons_of_mem _ hd))
    have h1 := ha.1
    rw [he,mul_zero,add_zero] at h1
    have h2 : ((m+s*n : ℕ):ℤ)+a.i+s*t = (m:ℤ)+a.i+(s:ℤ)*k := by
      push_cast
      rw [← hk]
      ring
    change Fits _ _ _ ({a with j:=t} :: liftRow t x) ∧ _
    rw [fits_cons]
    refine ⟨⟨⟨?_,ha.2⟩,hf⟩,?_⟩
    · change 0 ≤ ((m+s*n : ℕ):ℤ)+a.i+s*t
      rw [h2]; exact add_nonneg h1 (by positivity)
    have hh : offset s (m+s*n) {a with j:=t} = offset s m a + s*k := by
      simp only [offset,Int.ofNat_eq_natCast,h2,he,mul_zero,add_zero]
      rw [← Nat.cast_mul]
      omega
    change pack _ _ _ ({a with j:=t} :: liftRow t x) = _
    rw [pack,pack,hp,hh,digits_add,add_mul,mul_assoc]

lemma rows_pack (b s m : ℕ) (f : ℕ → ℕ → ℤ) (hn : j+l.length ≤ n+1) :
    Fits s (m+s*n) m (rows m f j l) ∧
      pack b s (m+s*n) (rows m f j l) = tableCode b s m n f j l := by
  induction l generalizing j with
  | nil => simp [Fits,rows,pack,tableCode]
  | cons u l ih =>
    rw [List.length_cons] at hn
    obtain ⟨hx,hz⟩ := row_fits s (f j) u (show 0+m ≤ m by omega)
    obtain ⟨ha,hp⟩ := lift_pack hx hz (show (n:ℤ)+j = ↑(n+j) by omega) b
    obtain ⟨hd,hq⟩ := lift_pack hx hz (show (n:ℤ) + -Int.ofNat j = ↑(n-j) by rw [Int.ofNat_eq_natCast]; omega) b
    obtain ⟨hg,hr⟩ := ih (j:=j+1) (by omega)
    rw [rows,tableCode,fits_append,fits_append,pack_append,pack_append,hp,hq,hr,
      row_pack b s _ _ (by omega),mul_add (rowCode ..)]
    exact ⟨⟨⟨ha,hd⟩,hg⟩,rfl⟩

lemma rows_weight (m j : ℕ) (f : ℕ → ℕ → ℤ) (l : Table) :
    weight (rows m f j l) = tableWeight m f j l := by
  induction l generalizing j with
  | nil => rfl
  | cons u l ih =>
    rw [rows,weight_append,weight_append,lift_weight,lift_weight,row_weight,ih,tableWeight]
    omega

end Tangential.Certificate
