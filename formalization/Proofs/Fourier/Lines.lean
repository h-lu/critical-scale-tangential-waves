module
public import Proofs.Fourier.Cylinder

/-! Exact counts for the lower line for all nonpositive thresholds. -/
public noncomputable section
namespace Tangential.Cells.Lines
open Set MeasureTheory
variable {c : Cells} (hc : c.Lines) {T : ℝ} (ht : 0 < T)
include hc ht

theorem band_counts (a : ℝ) (ha : a ≤ 0) :
    let E := fun j : ℤ => -c.a + (tau * j / T)^2
    let Uminus := liftLine c.lower
    let Qminus := cellQ (some T) Uminus
    ∃ d : ℕ, Exactly {j | E j < a} d ∧
      Count ℝ (Below (CellForm (some T)) (cellMass (some T)) Qminus a) d ∧
      ∃ m : ℕ, Exactly {j | E j = a} m ∧ Count ℝ
        (fun v => CellKernel (some T) (fun x => Uminus x - a/2) v ∧ v ≠ 0) m := by
  obtain ⟨l,b,h0,hp,_,hb,he⟩ := hc.lower_spectrum.cylinder hc.2.1 hc.lower_confines ht
  let E := fun j : ℤ => -c.a + (tau * j / T)^2
  let D := {j | E j < a}
  let N := {j | E j = a}
  have hD : D.Finite := (finite_bands ht hc.a_pos).subset fun j (hj : E j < a) => hj.le.trans ha
  have hN : N.Finite := (finite_bands ht hc.a_pos).subset fun j (hj : E j = a) => hj.le.trans ha
  let := hD.fintype
  let := hN.fintype
  have hE (j : ℤ) : bands T l (0,j) = E j := by simp [E,bands,Angle.freq,h0]
  refine ⟨Fintype.card D,⟨hD,(Set.fintypeCard_eq_ncard _).symm⟩,?_,
    Fintype.card N,⟨hN,(Set.fintypeCard_eq_ncard _).symm⟩,?_⟩
  · apply hb.count_below he (fun j : D => (0,j.val))
      (fun _ _ h => Subtype.ext (congrArg Prod.snd h)) hc.2.1.lift
    · intro j
      rw [hE]
      exact j.property
    · rintro ⟨i,j⟩ hj
      have hi : i = 0 := bands_base hp ha hj.le
      subst i
      rw [hE] at hj
      exact ⟨⟨j,hj⟩,rfl⟩
  · apply hb.count_kernel he (fun j : N => (0,j.val))
      (fun _ _ h => Subtype.ext (congrArg Prod.snd h))
    · intro j
      rw [hE]
      exact j.property
    · rintro ⟨i,j⟩ hj
      have hi : i = 0 := bands_base hp ha hj.le
      subst i
      rw [hE] at hj
      exact ⟨⟨j,hj⟩,rfl⟩

lemma resonant_labels (n : ℕ) (hn : 1 ≤ n) (he : T = n * c.LStar) :
    {j : ℤ | -c.a + (tau * j / T)^2 = 0} = {(n : ℤ), -(n : ℤ)} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : tau * (n : ℝ) / T = c.kStar := by
    rw [div_eq_iff ht.ne',he,LStar]
    field_simp [hc.kStar_pos.ne']
  have h2 : (tau * (n : ℝ) / T)^2 = c.a := by rw [h1,kStar,Real.sq_sqrt hc.a_pos.le]
  ext j
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  have hinj : Function.Injective (fun j : ℤ => tau * j / T) := by
    intro j k hj
    exact_mod_cast (mul_left_cancel₀ tau_pos.ne' ((div_left_inj₀ ht.ne').mp hj) : (j:ℝ) = k)
  have h3 : tau * (-(n : ℤ) : ℤ) / T = -(tau * (n : ℝ) / T) := by push_cast; ring
  have h4 : tau * (↑n : ℤ) / T = tau * (n : ℝ) / T := by push_cast; rfl
  rw [show -c.a + (tau * j / T)^2 = 0 ↔
      (tau * j / T)^2 = (tau * (n : ℝ) / T)^2 by rw [h2]; constructor <;> intro <;> linarith,
    sq_eq_sq_iff_eq_or_eq_neg,← h3,← h4]
  exact or_congr hinj.eq_iff hinj.eq_iff

theorem resonant_kernel (n : ℕ) (hn : 1 ≤ n) (he : T = n * c.LStar) :
    Count ℝ (fun v => CellKernel (some T) (liftLine c.lower) v ∧ v ≠ 0) 2 := by
  obtain ⟨_,_,_,m,hm,hk⟩ := hc.band_counts ht 0 le_rfl
  have hcard := hm.2
  rw [hc.resonant_labels ht n hn he,Set.ncard_pair (by omega)] at hcard
  simpa only [zero_div,sub_zero,← hcard] using hk


/- Only the nonlinear endpoint exclusion remains after the spectral calculation. -/
omit ht in
theorem counts_of_endpoint (hn : ¬ ∃ W, Wave c.upper W c.LStar) : c.LineCounts := by
  refine ⟨hc.upper_counts.1,hc.upper_counts.2,hc.lower_infinite,fun T h =>
    ⟨hc.band_counts h,fun n hn' he => ⟨hc.resonant_kernel h n hn' he,?_⟩⟩⟩
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [he,mul_div_cancel_left₀ _ hn0]

omit ht in
theorem line_counts (hw : c.WaveStatement) : c.LineCounts :=
  hc.counts_of_endpoint (by
    rintro ⟨W,hW⟩
    exact (lt_irrefl c.LStar) (hw.2.1 W _ hW).1)

end Tangential.Cells.Lines
