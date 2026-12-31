module
public import Proofs.Radial.Unbounded

/-! Alternating normal derivatives of the upper potential, in the
original variables, prior to the common rescaling. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {f g : Field} {V : Line} {n : ℕ}

lemma extend_right (hc : Continuous f) (h : ∀ x : Pt, 0 < x.1 → f x ≤ 0) :
    ∀ x ∈ right 0, f x ≤ 0 := by
  have hs : closure (Ioi 0 ×ˢ (univ : Set ℝ)) ⊆ {x | f x ≤ 0} :=
    closure_minimal (fun x hx => h x hx.1) (isClosed_le hc continuous_const)
  rw [closure_prod_eq,closure_Ioi,closure_univ] at hs
  exact fun _ hx => hs ⟨hx,trivial⟩

lemma Axial.prod_both_neg (h : Axial f) (k : Axial g) {x : Pt} (hn : 0 < n)
    (hf : ∀ i, 1 ≤ i → i < n → radial^[i] f x ≤ 0)
    (hg : ∀ i, 1 ≤ i → i < n → radial^[i] g x ≤ 0) :
    radial^[n] f x * g x + radial^[n] g x * f x ≤ radial^[n] (f*g) x := by
  have he := h.neg.prod_both k.neg (x := x) hn (fun i hi hi' => by
    rw [h.iter_neg,Pi.neg_apply]; exact neg_nonneg.mpr (hf i hi hi')) (fun i hi hi' => by
    rw [k.iter_neg,Pi.neg_apply]; exact neg_nonneg.mpr (hg i hi hi'))
  simpa only [neg_mul_neg,h.iter_neg,k.iter_neg,Pi.neg_apply] using he

namespace Radial
variable (hV : IsUpper V)
include hV

lemma potential_ineq (hn : 0 < n) {x : Pt}
    (hi : ∀ i, 1 ≤ i → i < n → radial^[i] (liftLine V) x ≤ 0) :
    2*V x.1 * radial^[n] (liftLine V) x ≤ radial^[n] (lap (liftLine V)) x := by
  have he : lap (liftLine V) = liftLine V * liftLine V - (fun y : Pt => y.1^2) := by
    ext y
    simp only [lap_line,Pi.sub_apply,Pi.mul_apply,liftLine]
    linarith [hV.matched.2.1 y.1]
  rw [he,(hV.axial.mul hV.axial).iter_sub axial_fst_sq,Pi.sub_apply]
  have hp := hV.axial.prod_both_neg hV.axial hn hi hi
  have hs : radial^[n] (fun y : Pt => y.1^2) x ≤ 0 := by
    cases n with
    | zero => omega
    | succ m => rw [radial_fst_higher]; split <;> norm_num
  rw [show V x.1 = liftLine V x from rfl]
  linarith only [hp,hs]

theorem potential_sign (n : ℕ) (hn : 1 ≤ n) :
    ∀ x ∈ right 0, radial^[n] (liftLine V) x ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ha := hV.axial.iter n
    obtain ⟨r,hg⟩ := upper_growth hV n
    have he : ∀ x ∈ right 0, lifted n (radial^[n] (liftLine V)) x ≤ 0 := by
      refine compare_growth hV (lifted_reg n ha) (hg.lift n)
        (fun x hx => (lift_zero hn x hx).le) ?_
      intro x hx hp
      have hpos := factor_pos n hx
      have h0 := pos_of_mul_pos_right hp hpos.le
      have h1 := potential_ineq hV hn (x := x)
        (fun i hi hj => ih i hj hi x hx.le)
      rw [lap_lift_iter n hV.axial]
      exact le_trans (le_of_eq (mul_left_comm _ _ _))
        ((mul_le_mul_of_nonneg_left h1 hpos.le).trans
          (le_add_of_nonneg_left (mul_nonneg (factor_subharmonic n hx) h0.le)))
    exact extend_right ha.smooth.continuous (fun x hx =>
      nonpos_of_mul_nonpos_right (he x hx.le) (factor_pos n hx))

end Radial

theorem IsUpper.complete (hV : IsUpper V) : CompletelyMonotone (-Gamma V) := by
  intro n s hs
  have hh := Radial.potential_sign hV (n+1) (by omega) (s,0) hs
  have he := (hV.axial.next.iter_neg n)
  rw [Function.iterate_succ_apply] at hh
  have hn : 0 ≤ radial^[n] (-radial (liftLine V)) (s,0) := by
    rw [he,Pi.neg_apply]; exact neg_nonneg.mpr hh
  have hn' := congrFun (radial_section (-radial (liftLine V)) n 0) s
  exact hn.trans_eq hn'

end Tangential

