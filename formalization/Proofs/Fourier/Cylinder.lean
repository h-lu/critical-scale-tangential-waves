module
public import Proofs.Fourier.Count

/-! All normal and angular modes of a lifted line. The normal spectrum
is shifted by one index internally, so that the ground state has label 0. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter

def bands (T : ℝ) (l : ℕ → ℝ) (r : ℕ × ℤ) := l r.1 + (Angle.freq T r.2)^2

theorem LineSpectrum.cylinder {T a : ℝ} {V φ : Line} (hs : LineSpectrum V a φ)
    (hm : MatchedLine V) (hV : Confines V) (ht : 0 < T) :
    ∃ (l : ℕ → ℝ) (b : ℕ × ℤ → Field),
      l 0 = a ∧ (∀ i, i ≠ 0 → 0 < l i) ∧
      (∀ j, b (0,j) = tensor φ (Angle.q T j)) ∧
      RealBasis (some T) b ∧ ∀ i, StrongMode (some T) (liftLine V) (bands T l i) (b i) := by
  obtain ⟨l,e,hl,_,h0,h2,he,_,h,_,hc⟩ := hs
  let b := fun r : ℕ × ℤ => tensor (e (r.1+1)) (Angle.q T r.2)
  let m := fun i => l (i+1)
  have hmodes (i : ℕ) := (h (i+1) (by omega)).1
  have hb (r : ℕ × ℤ) : StrongMode (some T) (liftLine V) (bands T m r) (b r) :=
    (hmodes r.1).tensor_mode hV hm ht r.2
  refine ⟨m,b,h0,fun i hi => ?_,fun j => ?_,⟨fun i => (hb i).l2,?_,?_,?_⟩,hb⟩
  · exact h2.trans_le (hl.monotoneOn (show 2 ∈ Ici (1:ℕ) from by decide)
      (show i+1 ∈ Ici 1 from Nat.succ_pos i) (by omega))
  · simp [b,he]
  · intro r
    unfold b
    rw [pair_tensor,spanZ,Angle.inner ht,ite_eq_left rfl,mul_one]
    simpa only [sq] using (h (r.1+1) (by omega)).2
  · rintro ⟨i,j⟩ ⟨k,u⟩ hne
    simp only [b,pair_tensor,spanZ,Angle.inner ht]
    split
    next hj =>
      have hn : i ≠ k := fun he => hne (Prod.ext he hj)
      have hl' : l (i+1) ≠ l (k+1) := hl.injOn.ne (show i+1 ∈ Ici 1 from Nat.succ_pos _)
        (show k+1 ∈ Ici 1 from Nat.succ_pos _) (by omega)
      rw [(hmodes i).orthogonal (hmodes k) hV hl',zero_mul]
    next => exact mul_zero _
  · intro v hv hv'
    refine tensor_complete ht (e := fun i => e (i+1)) (fun i => (hmodes i).2.1)
      (fun f hf hf' => hc f hf ?_) hv (fun i j => hv' (i,j))
    rintro (_|i) hi
    · omega
    · exact hf' i

lemma bands_base {l : ℕ → ℝ} {T a : ℝ} (hp : ∀ i, i ≠ 0 → 0 < l i) (ha : a ≤ 0)
    {r : ℕ × ℤ} (hr : bands T l r ≤ a) : r.1 = 0 := by
  by_contra hn
  exact (hr.trans ha).not_gt (add_pos_of_pos_of_nonneg (hp _ hn) (sq_nonneg _))

lemma finite_bands {T a : ℝ} (ht : 0 < T) (ha : 0 < a) :
    {j : ℤ | -a + (Angle.freq T j)^2 ≤ 0}.Finite := by
  let z := Real.sqrt a * T / tau
  refine (finite_Icc (-⌈z⌉) ⌈z⌉).subset ?_
  intro j hj
  have hh : |Angle.freq T j| ≤ Real.sqrt a := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt ha.le]
    change -a + (Angle.freq T j)^2 ≤ 0 at hj
    linarith
  have hl : |(j:ℝ)| ≤ z := by
    rw [Angle.freq,abs_div,abs_mul,abs_of_pos ht,abs_of_pos tau_pos] at hh
    unfold z
    rw [le_div_iff₀ tau_pos,mul_comm]
    exact (div_le_iff₀ ht).mp hh
  have h := abs_le.mp (hl.trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

end Tangential

