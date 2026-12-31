module
public import Proofs.Radial.Bound

/-! The weighted bounds persist through any finite number of Γ operations. -/
public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {f : Field} {V : Line} {r : ℝ} {n : ℕ}

lemma coord_le (h : Axial f) (n : ℕ) (s z : ℝ) (hs : 0 ≤ s) :
    ∃ u ∈ Icc 0 s, |dx^[n] (radial f) (s,z)| ≤ |dx^[n+2] f (u,z)| := by
  rcases hs.eq_or_lt with rfl|hs
  · refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    have hh := congrArg abs (coordinate_der h n (0,z))
    simp only [zero_mul,zero_add,abs_mul,abs_neg,abs_of_pos
      (show 0 < (n:ℝ)+1 by positivity)] at hh
    rw [← hh]
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)
  obtain ⟨u,hu,h'⟩ := coord_low h n s z hs
  exact ⟨u,Ioo_subset_Icc_self hu,h'⟩

lemma desc (h : Axial f) (hn : ∀ i ≤ n+2, Control r (dx^[i] f)) :
    Control r (dx^[n] (radial f)) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  have hf : Control r ((Prod.fst : Field)*dx^[n] (radial f)) := by
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply,coord_radial h]
      exact (hn 1 (by decide)).neg
    | succ m =>
      have he : (Prod.fst : Field)*dx^[m+1] (radial f) =
          -dx^[m+2] f + (-(m+1:ℝ)) • dx^[m] (radial f) := by
        ext x
        simp only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
        linarith [coordinate_der h m x]
      rw [he]
      exact (hn _ (by omega)).neg.add ((ih m (by omega) (fun i hi => hn i (by omega))).smul _)
  obtain ⟨C,hC,hc⟩ := hf
  obtain ⟨D,hD,hd⟩ := hn _ le_rfl
  refine ⟨max C (D*Real.exp |r|),by positivity,fun s hs z => ?_⟩
  rcases le_total 1 s with h1|h1
  · have hh := hc s hs z
    simp only [Pi.mul_apply,abs_mul,abs_of_nonneg hs] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) h1).trans (hh.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  obtain ⟨u,hu,hh⟩ := coord_le h n s z hs
  have hx : r*u ≤ |r| + r*s := by
    have ht : |u-s| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hz : r*(u-s) ≤ |r| := (le_abs_self (r*(u-s))).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht)
    linarith
  refine hh.trans ((hd u hu.1 z).trans ?_)
  calc
    _ ≤ D * Real.exp (|r|+r*s) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hD.le
    _ = D * Real.exp |r| * Real.exp (r*s) := by rw [Real.exp_add,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

lemma Controls.next (h : Axial f) (hb : Controls r (n+2) f) : Controls r n (radial f) :=
  fun _ hi => desc h (fun i hi' => hb i (by omega))

lemma iter_control (h : Axial f) (n m : ℕ) (hb : Controls r (m+2*n) f) :
    Controls r m (radial^[n] f) := by
  induction n generalizing m with
  | zero => simpa using hb
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Controls.next (h.iter n) (ih (m+2) (by
      rw [show m+2+2*n = m+2*(n+1) by omega]
      exact hb))

lemma bound_iter (h : Axial f) (n : ℕ) (hb : ∀ i, Control r (dx^[i] f)) :
    Control r (radial^[n] f) :=
  iter_control h n 0 (fun i _ => hb i) 0 le_rfl

lemma controls_common (h : ∀ n, ∃ r, Control r (dx^[n] f)) (m : ℕ) :
    ∃ r, Controls r m f := by
  induction m with
  | zero =>
    obtain ⟨r,hr⟩ := h 0
    exact ⟨r,fun i hi => (show i = 0 by omega).symm ▸ hr⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨t,ht⟩ := h (n+1)
    refine ⟨max r t,fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl|hi
    · exact ht.mono (le_max_right _ _)
    exact (hr i (by omega)).mono (le_max_left _ _)

lemma upper_growth (hV : IsUpper V) (n : ℕ) :
    ∃ r, Control r (radial^[n] (liftLine V)) := by
  have hh (i : ℕ) : ∃ r, Control r (dx^[i] (liftLine V)) := by
    have hd : Rates.Higher Rates.Growth (0+i) (fun _ : Unit => liftLine V) := Rates.upper _ hV _
    obtain ⟨r,_,hr⟩ := (hd.iter_dx (m := i)).base.2
    exact ⟨r,Control.of_bound hr⟩
  obtain ⟨r,h⟩ := controls_common hh (0+2*n)
  exact ⟨r,iter_control hV.axial n 0 h 0 le_rfl⟩

lemma rapid_dx (h : ∀ n, Rates.Higher Rates.Rapid n (fun _ : Unit => f))
    (i : ℕ) : Control 0 (dx^[i] f) :=
  Control.of_bound (((h (0+i)).iter_dx (m := i)).base.2 1 one_pos |>.mono (by norm_num))

end Tangential.Radial

