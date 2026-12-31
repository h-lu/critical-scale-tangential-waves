module
public import Proofs.Radial.Potential

/-! A maximum principle for the radial lifts of the linearized deficit
operator, on a finite or infinite tangential interval. -/
public noncomputable section
namespace Tangential.Radial
open Set
open scoped ContDiff
variable {V : Line} {W f : Field} {S : Set ℝ} {n : ℕ}

lemma extend_product (hc : Continuous f)
    (h : ∀ x : Pt, 0 < x.1 → x.2 ∈ S → 0 ≤ f x) :
    ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ f x := by
  have hh : closure (Ioi 0 ×ˢ S) ⊆ {x | 0 ≤ f x} :=
    closure_minimal (fun x hx => h x hx.1 hx.2) (isClosed_le continuous_const hc)
  rw [closure_prod_eq,closure_Ioi] at hh
  exact fun _ hx hz => hh ⟨hx,subset_closure hz⟩

lemma max_lift (hw : PositiveCell V W) (hV : IsUpper V) (hn : 0 < n) (hs : IsClosed S)
    (hf : Axial f) (hb : ∃ B, ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → lifted n (-f) x ≤ B)
    (hz : ∀ x : Pt, 0 < x.1 → x.2 ∈ S → x.2 ∉ interior S → 0 ≤ f x)
    (he : ∀ x : Pt, 0 < x.1 → x.2 ∈ interior S →
      lap f x - (2*n:ℝ)*radial f x ≤ 2*(V x.1-W x)*f x) :
    ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ f x := by
  let D : Set Pt := Ici 0 ×ˢ S
  have hc : IsClosed D := isClosed_Ici.prod hs
  have hi : interior D = Ioi 0 ×ˢ interior S := by simp [D,interior_prod_eq]
  obtain ⟨p⟩ := barrier hw hV
  obtain ⟨q⟩ := p.mono (D := D) (fun x hx => hx.1)
  have h1 : ∀ x ∈ D, lifted n (-f) x ≤ 0 := by
    have hB : 0 ≤ 2*supAbs univ W := mul_nonneg (by norm_num) hw.sup_pos.le
    refine q.nonpos hc (lifted_reg n hf.neg) ?_ ?_ hB ?_ ?_
    · obtain ⟨C,hC⟩ := hb
      exact ⟨C, fun x hx => hC x hx.1 hx.2⟩
    · intro x hx hxi
      rcases (show 0 ≤ x.1 from hx.1).eq_or_lt with h|h
      · exact (lift_zero hn x h.symm).le
      have h0 := hz x h hx.2 (fun h' => hxi (hi.symm ▸ (show x ∈ Ioi 0 ×ˢ interior S from ⟨h,h'⟩)))
      exact mul_nonpos_of_nonneg_of_nonpos (factor_pos n h).le (neg_nonpos.mpr h0)
    · intro x _
      change _ ≤ 2*(V x.1-W x)
      linarith [hV.pos x.1,(le_abs_self _).trans (hw.2.1.le_sup x)]
    · intro x hx hpos
      rw [hi] at hx
      refine lift_inequality hf.neg x hx.1 hpos ?_
      rw [lap_neg,radial_neg hf,Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,
        Pi.smul_apply,smul_eq_mul,Pi.sub_apply,liftLine]
      linarith only [he x hx.1 hx.2]
  apply extend_product hf.smooth.continuous
  intro x hx hz'
  have hh : factor n x * (-f x) ≤ 0 := h1 x ⟨hx.le,hz'⟩
  exact neg_nonpos.mp (nonpos_of_mul_nonpos_right hh (factor_pos n hx))

lemma max_iter (hw : PositiveCell V W) (hV : IsUpper V) (hn : 0 < n) (hs : IsClosed S)
    (hf : Axial f) (hb : ∀ b : ℝ, 0 < b → Control (-b) (radial^[n] f))
    (hz : ∀ x : Pt, 0 < x.1 → x.2 ∈ S → x.2 ∉ interior S → 0 ≤ radial^[n] f x)
    (he : ∀ x : Pt, 0 < x.1 → x.2 ∈ interior S →
      radial^[n] (lap f) x ≤ 2*(V x.1-W x)*radial^[n] f x) :
    ∀ x : Pt, 0 ≤ x.1 → x.2 ∈ S → 0 ≤ radial^[n] f x := by
  refine max_lift hw hV hn hs (hf.iter _) ?_ hz (fun x hx hz' => ?_)
  · obtain ⟨C,hC⟩ := bounded_lift hb n
    refine ⟨C,fun x hx _ => ?_⟩
    rw [lifted,mul_neg,Pi.neg_apply]
    exact (neg_le_abs _).trans (hC x hx)
  simpa only [hf.iter_lap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using he x hx hz'

end Tangential.Radial

