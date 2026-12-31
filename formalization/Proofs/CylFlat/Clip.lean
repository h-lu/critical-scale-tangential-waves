module
public import Proofs.CylFlat.Comparison

/-! Clipping the four principal perturbations on an arbitrary normal strip. -/
@[expose] public noncomputable section
namespace Tangential.CylFlat
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylLow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u : Field} {B C D T L R l e : ℝ} {S : System c T M V} {X Y : H T}


open CylPatch

def Close (M : Field) (R r : ℝ) :=
  ∀ p : Pt, |p.1| ≤ R → |M p-1| ≤ r ∧ |(M p)⁻¹-1| ≤ r ∧ |dx M p| ≤ r ∧ |dy M⁻¹ p| ≤ r

lemma mask (ht : 0 < T) (R : ℝ) :
    ∃ χ, Strip T (R+2) χ ∧ Covers R χ ∧ ∀ p, |χ p| ≤ 1 := by
  obtain ⟨w,hw,hb,he,_,hs⟩ := (isCompact_Icc (a:=-(R+1)) (b:=R+1)).exists_contDiff_cutoff
    (isOpen_Ioo (a:=-(R+2)) (b:=R+2)) (Icc_subset_Ioo (by linarith) (by linarith))
  refine ⟨liftLine w,⟨⟨hw.comp contDiff_fst,rfl⟩,ht,?_⟩,?_,fun p => ?_⟩
  · intro p hp
    change w p.1 = 0
    exact image_eq_zero_of_notMem_tsupport (fun h =>
      hp.not_ge (abs_le.mpr ⟨(hs h).1.le,(hs h).2.le⟩))
  · intro p hp
    filter_upwards [continuous_fst.abs.continuousAt.eventually
      (ge_mem_nhds (show |p.1| < R+1 by linarith))] with q h using interior_subset (he (abs_le.mp h))
  exact (abs_of_nonneg (hb (mem_range_self p.1)).1).trans_le (hb (mem_range_self p.1)).2

lemma clip {χ : Field} (hχ : Strip T (R+2) χ) (hc : Covers R χ) (hb : ∀ p, |χ p| ≤ 1)
    (hr : 0 ≤ r) (hf : Smooth T f) (h : ∀ p : Pt, |p.1| ≤ R+2 → |f p| ≤ r) :
    ∃ w : SupField, Smooth T (w:Field) ∧ ‖w‖ ≤ r ∧ ∀ p : Pt, |p.1| ≤ R → w p = f p := by
  have hs := hχ.toSmooth.mul hf
  have he (p) : |(χ*f) p| ≤ r := by
    rw [Pi.mul_apply,abs_mul]
    rcases le_or_gt |p.1| (R+2) with hp|hp
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hb p)).trans (h p hp)
    rw [hχ.off p hp,abs_zero,zero_mul]; exact hr
  obtain ⟨w,hw,hn⟩ := CylForm.pack hs hr he
  exact ⟨w,hw.symm ▸ hs,hn,fun p hp => (congrFun hw p).trans (by
    rw [Pi.mul_apply,hc.value hp,one_mul])⟩

lemma clip_solution (S : System c T M V) (X : H T) (hf : Smooth T (S.frame.B X))
    (hr : 0 ≤ r) (hm : Close M (R+2) r) :
    ∃ Y : H T, Smooth T (S.frame.B Y) ∧ ‖Y‖ ≤ 16*r*‖X‖ ∧
      ∀ p : Pt, |p.1| ≤ R → Galerkin.A c.upper (S.frame.B Y) p =
        perturb S.coeff.d S.coeff.e S.coeff.j S.coeff.k (S.frame.B X) p := by
  obtain ⟨χ,hχ,hc,hb⟩ := mask S.frame.pos R
  obtain ⟨d₁,h1,hd,hd'⟩ := clip hχ hc hb hr S.coeff.hd (fun p hp => by
    simpa only [← S.normal p,add_comm (1:ℝ),add_sub_cancel_right] using (hm p hp).1)
  obtain ⟨e₁,h2,he,he'⟩ := clip hχ hc hb hr S.coeff.he (fun p hp => by
    simpa only [← S.tangent p,add_comm (1:ℝ),add_sub_cancel_right] using (hm p hp).2.1)
  obtain ⟨j,h3,hj,hj'⟩ := clip hχ hc hb hr S.coeff.hj (fun p hp => by
    rw [congrFun S.first]; exact (hm p hp).2.2.1)
  obtain ⟨k,h4,hk,hk'⟩ := clip hχ hc hb hr S.coeff.hk (fun p hp => by
    rw [congrFun S.second]; exact (hm p hp).2.2.2)
  obtain ⟨Y,hy,hn,ht⟩ := corrected S X hf h1 h2 h3 h4 hd he hj hk
  refine ⟨Y,hy,hn,fun p hp => ?_⟩
  simp only [ht,perturb,Pi.add_apply,Pi.mul_apply,hd' p hp,he' p hp,hj' p hp,hk' p hp]

end Tangential.CylFlat
