module
public import Proofs.Local.Sign

/-! A gap above the three lowest angular modes uniform in the physical
period. The same normal basis is used throughout the interval. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory
variable {c : Cells} {t : Option ℝ} {U V : Field} {δ ε : ℝ}

lemma ThreeGap.perturb (h : ThreeGap t U δ) (hu : Matched U) (hv : Matched V)
    (he : ∀ x, 2 * (U x - V x) ≤ δ - ε) : ThreeGap t V ε := by
  obtain ⟨b,hb,hg⟩ := h
  refine ⟨b,hb,fun v hw ho => ?_⟩
  have hi : cellQ t U v ≤ cellQ t V v + (δ-ε) * cellMass t v := by
    rw [q_eq,q_eq,cellMass,sqMass,← integral_const_mul,
      ← integral_add (hw.int_density hv) (hw.int_mass.const_mul _)]
    apply integral_mono (hw.int_density hu) ((hw.int_density hv).add (hw.int_mass.const_mul _))
    intro x
    simp only [Pi.add_apply,density]
    linarith only [mul_le_mul_of_nonneg_right (he x) (sq_nonneg (v.1 x))]
  linarith only [hi,hg _ hw ho]

lemma high_band {T : ℝ} (ha : c.a ≤ 2*(tau/T)^2) {j : ℤ}
    (hj : ¬ (j = 0 ∨ j = 1 ∨ j = -1)) : c.a ≤ -c.a + (Angle.freq T j)^2 := by
  have hs : (4:ℝ) ≤ (j:ℝ)^2 := by
    rcases (show j ≤ -2 ∨ 2 ≤ j by omega) with h|h
    · have h' : (j:ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith
    have h' : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
    nlinarith
  rw [Angle.freq,mul_div_right_comm,mul_pow]
  linarith only [ha,mul_le_mul_of_nonneg_left hs (sq_nonneg (tau/T))]

theorem Cells.Lines.three_gap (hc : c.Lines) : ∃ δ : ℝ, 0 < δ ∧
    ∀ T : ℝ, 0 < T → c.a ≤ 2*(tau/T)^2 → ThreeGap (some T) (liftLine c.lower) δ := by
  obtain ⟨l,e,hl,_,h0,h2,_,_,h,_,htot⟩ := hc.lower_spectrum
  let δ := min c.a (l 2)
  refine ⟨δ,lt_min hc.a_pos h2,fun T ht ha => ?_⟩
  let b := fun r : ℕ × ℤ => tensor (e (r.1+1)) (Angle.q T r.2)
  let m := fun i => l (i+1)
  have hmodes (i : ℕ) := (h (i+1) (by omega)).1
  have hb (r : ℕ × ℤ) : StrongMode (some T) (liftLine c.lower) (bands T m r) (b r) :=
    (hmodes r.1).tensor_mode hc.lower_confines hc.2.1 ht r.2
  have hf : RealBasis (some T) b := by
    refine ⟨fun i => (hb i).l2,?_,?_,?_⟩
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
        rw [(hmodes i).orthogonal (hmodes k) hc.lower_confines hl',zero_mul]
      next => exact mul_zero _
    · intro v hv hv'
      refine tensor_complete ht (e := fun i => e (i+1)) (fun i => (hmodes i).2.1)
        (fun f hf hf' => htot f hf ?_) hv (fun i j => hv' (i,j))
      rintro (_|i) hi
      · omega
      · exact hf' i
  let j : Fin 3 → ℤ := ![0,1,-1]
  refine ⟨fun i => b (0,j i),fun i => hf.l2 _,fun v hv ho =>
    hf.minmax hc.2.1.lift hb hv ?_⟩
  rintro ⟨i,k⟩ hk
  change l (i+1) + (Angle.freq T k)^2 < δ at hk
  by_cases hi : i = 0
  · subst i
    rw [zero_add,h0] at hk
    have hs : k = 0 ∨ k = 1 ∨ k = -1 := by
      by_contra hn
      exact hk.not_ge ((min_le_left _ _).trans (high_band ha hn))
    rcases hs with rfl|rfl|rfl
    · exact ho 0
    · exact ho 1
    · exact ho 2
  have hle : l 2 ≤ l (i+1) := hl.monotoneOn (by decide : 2 ∈ Ici (1:ℕ))
    (show i+1 ∈ Ici 1 from Nat.succ_pos i) (by omega)
  exact (hk.not_ge (((min_le_right _ _).trans hle).trans
    (le_add_of_nonneg_right (sq_nonneg _)))).elim

end Tangential
