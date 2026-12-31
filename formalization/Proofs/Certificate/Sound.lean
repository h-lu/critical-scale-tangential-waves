module
public import Proofs.Certificate.Tape
public import Proofs.Certificate.Extraction

/-! The circuit has a compositional interpretation as an actual
function of two real variables. Products are ordinary products of
those functions. -/
@[expose] public noncomputable section
namespace Tangential.Certificate
open Real
variable {b s n m r t k : ℕ} {x y : Series} {u v : Tape} {f g : Field} {l : Table}

lemma scale_pack (b s n : ℕ) (q : ℤ) (x : Series) :
    pack b s n (scale q x) = q * pack b s n x := by
  induction x with
  | nil => simp [scale,pack]
  | cons a l ih =>
    change pack _ _ _ ({a with v:=q*a.v} :: scale q l) = _
    rw [pack,pack,ih]
    simp only [offset]
    ring

lemma scale_weight (q : ℤ) (x : Series) :
    weight (scale q x) = q.natAbs * weight x := by
  induction x with
  | nil => simp [scale,weight]
  | cons a l ih =>
    change weight ({a with v:=q*a.v} :: scale q l) = _
    rw [weight,weight,ih]
    simp only [Int.natAbs_mul,mul_add]

def Enc (b s n m : ℕ) (u : Tape) (f : Field) :=
  ∃ x, Fits s n m x ∧ Sym x ∧ pack b s n x = u.code ∧ weight x ≤ u.budget ∧
    ∀ p : Pt, re x (π*p.1) p.2 = f p

namespace Enc

lemma const (b s n m : ℕ) (q : ℤ) :
    Enc b s n m (.const b n q) (fun _ => (q:ℝ)) := by
  refine ⟨[⟨0,0,q⟩],?_,?_,?_,?_,?_⟩
  · simp [Fits]
  · intro u v; simp [im,phase]
  · simp [Tape.const,pack,offset]
  · simp [Tape.const,weight]
  intro p; simp [re,phase]

lemma tab (b s m : ℕ) (a : ℕ → ℕ → ℤ) (hl : l.length ≤ n+1) :
    Enc b s (m+s*n) m (.tab b s m n a l)
      (fun p => re (rows m a 0 l) (π*p.1) p.2) := by
  obtain ⟨hf,hp⟩ := rows_pack b s m a (l:=l) (n:=n) (j:=0) (by omega)
  exact ⟨_,hf,rows_sym m a 0 l,hp,(rows_weight ..).le,fun _ => rfl⟩

lemma add (h : Enc b s n m u f) (l : Enc b s n m v g) :
    Enc b s n m (u.add v) (f+g) := by
  obtain ⟨x,hx,hs,hp,hw,he⟩ := h
  obtain ⟨y,hy,ht,hq,hy',he'⟩ := l
  refine ⟨_,fits_append.mpr ⟨hx,hy⟩,hs.add ht,?_,?_,fun p => ?_⟩
  · simp only [Tape.add,pack_append,hp,hq]
  · rw [weight_append]; exact Nat.add_le_add hw hy'
  rw [re_append,he,he',Pi.add_apply]

lemma times (h : Enc b s n m u f) (q : ℤ) :
    Enc b s n m (u.times q) ((q:ℝ) • f) := by
  obtain ⟨x,hx,hs,hp,hw,he⟩ := h
  refine ⟨_,?_,hs.scale q,?_,?_,fun p => ?_⟩
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact hx d hd
  · rw [scale_pack,hp]; rfl
  · rw [scale_weight]; exact Nat.mul_le_mul_left _ hw
  rw [re_scale,he,Pi.smul_apply,smul_eq_mul]

lemma mul (h : Enc b s n m u f) (l : Enc b s r t v g) :
    Enc b s (n+r) (m+t) (u.mul v) (f*g) := by
  obtain ⟨x,hx,hs,hp,hw,he⟩ := h
  obtain ⟨y,hy,ht,hq,hy',he'⟩ := l
  refine ⟨_,hx.prod hy,hs.mul ht,?_,?_,fun p => ?_⟩
  · rw [hx.pack_product hy,hp,hq]; rfl
  · rw [weight_product]; exact Nat.mul_le_mul hw hy'
  rw [re_product ht,he,he',Pi.mul_apply]

lemma pad (h : Enc b s n m u f) (r t : ℕ) :
    Enc b s (n+r) (m+t) (u.pad b r) f := by
  simpa only [Tape.mul,Tape.const,Tape.pad,Int.cast_one,one_mul,Int.natAbs_one,mul_one,
    show (fun _ : Pt => (1:ℝ)) = (1:Field) from rfl] using h.mul (const b s r t 1)

lemma continuous (h : Enc b s n m u f) : Continuous f := by
  obtain ⟨x,_,_,_,_,he⟩ := h
  have he' : waveSum 0 x = f := by ext p; simp [waveSum,he]
  rw [← he']
  exact wave_cont ..

lemma bound (h : Enc b s n m u f) (p : Pt) : |f p| ≤ (u.budget:ℝ) := by
  obtain ⟨x,_,_,_,hw,he⟩ := h
  rw [← he]
  exact (re_bound ..).trans (by exact_mod_cast hw)

lemma read (h : Enc b s n m u f) (hv : u.valid b s m r = true) :
    |(M:ℝ)*avg (fun p => p.1^(2*r)*f p) - u.central b s n m r| ≤
      (u.budget:ℝ)*10000 := by
  obtain ⟨x,hx,_,hp,hw,he⟩ := h
  simp only [Tape.valid,Bool.and_eq_true,decide_eq_true_eq,Int.ofNat_eq_natCast] at hv
  have hB : 2*(weight x:ℤ)*weight (moments r m) < digits b 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hw) (by norm_num)) (by positivity)) hv.2
  have hh := hx.read_avg hv.1.1 hv.1.2 hB
  have he' : waveSum r x = fun p => p.1^(2*r)*f p := by
    ext p
    rw [waveSum,he]
  rw [he',hp] at hh
  unfold Tape.central
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) (by norm_num))

lemma upper (h : Enc b s n m u f) (hv : u.valid b s m r = true) :
    (M:ℝ)*avg (fun p => p.1^(2*r)*f p) ≤ u.upper b s n m r := by
  have hh := (abs_le.mp (h.read hv)).2
  simp only [Tape.upper,Int.ofNat_eq_natCast,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  linarith

end Enc
end Tangential.Certificate
