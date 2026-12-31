module
public import Proofs.IndexStrip.Reflection

/-! On every subcritical half-period the constant angular ground mode is the sole obstruction. -/
@[expose] public noncomputable section
namespace Tangential.IndexStrip
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Ends

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v : Jet} {f W U : Field} {i j : ℕ} {C B T M K l ε : ℝ}

lemma flat (hc : c.Lines) (hl : 0 < l) (hs : 2*l < c.LStar) :
    ∃ δ > 0, Rank l (liftLine c.lower) δ 1 := by
  let T := 2*l
  have ht : 0 < T := by unfold T; positivity
  have hτ : 0 < tau/T := div_pos tau_pos ht
  have ha : c.a < (tau/T)^2 := by
    rw [← hc.kStar_sq]
    apply pow_lt_pow_left₀ _ hc.kStar_pos.le (by decide)
    rw [lt_div_iff₀ ht,← hc.critical_period]
    exact mul_lt_mul_of_pos_left hs hc.kStar_pos
  obtain ⟨l₀,e,hl₀,_,h0,h2,_,_,h,_,htot⟩ := hc.lower_spectrum
  let δ := min ((tau/T)^2-c.a) (l₀ 2)
  let b := fun r : ℕ × ℤ => tensor (e (r.1+1)) (Angle.q T r.2)
  let m := fun i => l₀ (i+1)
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
        have hl₀' : l₀ (i+1) ≠ l₀ (k+1) := hl₀.injOn.ne (show i+1 ∈ Ici 1 from Nat.succ_pos _)
          (show k+1 ∈ Ici 1 from Nat.succ_pos _) (by omega)
        rw [(hmodes i).orthogonal (hmodes k) hc.lower_confines hl₀',zero_mul]
      next => exact mul_zero _
    · intro v hv hv'
      refine tensor_complete ht (e := fun i => e (i+1)) (fun i => (hmodes i).2.1)
        (fun f hf hf' => htot f hf ?_) hv (fun i j => hv' (i,j))
      rintro (_|i) hi
      · omega
      · exact hf' i
  refine ⟨δ,lt_min (sub_pos.mpr ha) h2,?_⟩
  suffices Rank l (liftLine c.lower) δ (Fintype.card Unit) by simpa using this
  refine rank hl hc.2.1 (fun _ : Unit => b (0,0)) (fun _ => hf.l2 _) ?_
  intro v hv ho
  refine hf.minmax hc.2.1.lift hb hv ?_
  rintro ⟨i,j⟩ hj
  change l₀ (i+1) + (Angle.freq T j)^2 < δ at hj
  by_cases hi : i = 0
  · subst i
    by_cases hj' : j = 0
    · subst j
      exact ho ()
    have h₁ : (1:ℝ) ≤ (j:ℝ)^2 := by
      rcases (show j ≤ -1 ∨ 1 ≤ j by omega) with h'|h'
      · have hh : (j:ℝ) ≤ -1 := by exact_mod_cast h'
        nlinarith
      have hh : (1:ℝ) ≤ j := by exact_mod_cast h'
      nlinarith
    rw [zero_add,h0,Angle.freq,mul_div_right_comm,mul_pow] at hj
    exact (hj.not_ge ((min_le_left _ _).trans (by
      linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (tau/T))]))).elim
  have hle : l₀ 2 ≤ l₀ (i+1) := hl₀.monotoneOn (by decide : 2 ∈ Ici (1:ℕ))
    (show i+1 ∈ Ici 1 from Nat.succ_pos i) (by omega)
  exact (hj.not_ge (((min_le_right _ _).trans hle).trans
    (le_add_of_nonneg_right (sq_nonneg _)))).elim

end Tangential.IndexStrip
