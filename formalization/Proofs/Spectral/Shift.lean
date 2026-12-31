module
public import Proofs.Spectral.Windows
public import Proofs.Certificate.Sound

/-! The shifted exponential is not real by itself. Its product with
a real Fourier sum gives exactly the required cosine in the real part. -/
@[expose] public noncomputable section
namespace Tangential.Spectral
open Certificate
open Real hiding digits
variable {s m n r i j : ℕ} {u : Tape} {f : Field} {d : ℤ}

lemma extract_window (v : ℤ) (n : ℕ) (hi : i ≤ 24) :
    extract (window v n) i = digit bits (n+i) v := by
  rw [← readBlock_eq]
  unfold extract window readBlock
  dsimp only
  let a := 2*v/digits bits n
  let D := digits bits i
  let B := digits bits 1
  let Z := 2*digits bits 25
  have he : a%Z+D = a+D-2*D*(B*(digits bits (24-i)*(a/Z))) := by
    have h : Z = 2*D*(B*digits bits (24-i)) := by
      unfold Z D B
      rw [← digits_add,mul_assoc,← digits_add,show i+(1+(24-i))=25 by omega]
    rw [← show a - Z*(a/Z) = a%Z from (sub_eq_iff_eq_add.mpr (Int.emod_add_mul_ediv a Z).symm)]
    have h' := congrArg (· * (a/Z)) h
    linarith only [h']
  have hd : 0 < D := digits_pos ..
  change ((a%Z+D)/(2*D)+B/2)%B-B/2 = ((a+D)/(2*D)+B/2)%B-B/2
  rw [he,Int.sub_mul_ediv_left _ _ (show 2*D ≠ 0 by positivity),sub_add_eq_add_sub,Int.sub_mul_emod_self_left]

def wave (f : Field) (i j : ℕ) : Field :=
  fun p => cos (i*(π*p.1)+j*p.2)*f p
def powField (r : ℕ) (f : Field) : Field := fun p => p.1^(2*r)*f p

lemma wave_continuous (hf : Continuous f) (i j : ℕ) : Continuous (wave f i j) := by
  exact Continuous.mul (by fun_prop) hf

lemma pow_continuous (hf : Continuous f) (r : ℕ) : Continuous (powField r f) :=
  (continuous_fst.pow _).mul hf

lemma shift_avg (h : Enc bits s n m u f) (hv : sound s m r u d = true)
    (hi : i ≤ 24) (j : ℕ) :
    |(M:ℝ)*avg (wave (powField r f) i j) -
      extract (window (productCode s m r u) (n+(m+24)+s*j)) i| ≤
    10000000000 * (d:ℝ) := by
  obtain ⟨x,hx,hs,hp,hw,he⟩ := h
  simp only [sound,Tape.valid,Bool.and_eq_true,decide_eq_true_eq,Int.ofNat_eq_natCast] at hv
  let y : Series := [⟨-↑i,-↑j,1⟩]
  have hy : Fits s (i+s*j) 24 y := by
    simp only [y,Fits,List.mem_singleton,forall_eq,Nat.cast_add,Nat.cast_mul,abs_neg,
      Nat.abs_cast]
    exact ⟨by linarith,by exact_mod_cast hi⟩
  have hY : pack bits s (i+s*j) y = 1 := by
    simp only [y,pack,offset,Nat.cast_add,Nat.cast_mul,Int.ofNat_eq_natCast]
    rw [show (i:ℤ)+s*j+ -i+s*(-(j:ℤ)) = 0 by ring]
    simp [digits]
  have hW : weight (product y x) = weight x := by simp [weight_product,y,weight]
  have hB : 2*(weight (product y x):ℤ)*weight (moments r (24+m)) < digits bits 1 := by
    rw [hW,add_comm 24]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hw) (by norm_num)) (by positivity)) hv.1.2
  have hh := (hy.prod hx).read_avg hv.1.1.1 (by rw [add_comm 24]; exact hv.1.1.2) hB
  have ha : waveSum r (product y x) = wave (powField r f) i j := by
    ext p
    rw [waveSum,re_product hs,he]
    simp only [wave,powField,y,re,phase,Int.cast_one,Int.cast_neg,Int.cast_natCast,
      neg_mul,← neg_add,cos_neg]
    ring
  rw [ha,hW,hy.pack_product hx,hY,one_mul,hp,add_comm 24] at hh
  rw [extract_window _ _ hi,productCode,show n+(m+24)+s*j+i=i+s*j+n+(m+24) by omega]
  have hw' : (weight x:ℤ) ≤ 1000000*d := (Int.ofNat_le.mpr hw).trans hv.2
  rify at hw'
  exact hh.trans (by linarith only [hw'])

end Tangential.Spectral
