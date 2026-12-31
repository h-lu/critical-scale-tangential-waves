module
public import Proofs.Spectral.Approximation

/-! Strict control of the rounding error by the subtracted diagonal
and the resulting real, positive semidefinite comparison. -/
public noncomputable section
namespace Tangential.Spectral
open Finset Rect

lemma row_pair {a e : ℝ} (u v : ℝ) (ha : 0 ≤ a) (he : |e| ≤ a) :
    -(a/2*u^2+a/2*v^2) ≤ u*v*e := by
  have hh := mul_le_mul_of_nonneg_left he (abs_nonneg (u*v))
  rw [← abs_mul,abs_mul u v] at hh
  have h₁ := mul_nonneg ha (sq_nonneg (|u|-|v|))
  rw [sub_sq,sq_abs,sq_abs] at h₁
  linarith only [h₁,(abs_le.mp hh).1]

lemma quad_lb {a : ℝ} {m : Vec} {E : Mat} {n : ℕ}
    (ha : 0 ≤ a) (hn : n ≤ 200)
    (hm : ∀ i, 200*a ≤ m i) (he : ∀ i < n, ∀ j < n, |E i j| ≤ a) (u : Vec) :
    0 ≤ quad (range n) (diag m) u + quad (range n) E u := by
  let s := range n
  have h : (∑ i ∈ s, ∑ j ∈ s, -(a/2*u i^2+a/2*u j^2)) ≤ quad s E u :=
    sum_le_sum fun i hi => sum_le_sum fun j hj =>
      row_pair _ _ ha (he i (mem_range.mp hi) j (mem_range.mp hj))
  simp only [sum_neg_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,s,card_range,← mul_sum] at h
  rw [quad_diag]
  refine le_trans ?_ (add_le_add (le_refl _) h)
  have hl : ∑ i ∈ range n, (n:ℝ)*(a*u i^2) ≤ ∑ i ∈ range n, u i^2*m i := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc,mul_comm _ (u i^2)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha).trans (hm i)) (sq_nonneg _)
  simp only [← mul_sum] at hl
  linarith only [hl]

namespace Plan
variable {p : Plan} {U : Field}

theorem psd (hr : p.Ready) (hn : p.n ≤ 200)
    (hb : Compressed p.height p.b U) (hc : Compressed p.height p.c (U*U))
    (u : Vec) : 0 ≤ quad (range p.n) (p.target U) u := by
  have hx := quad_lb (E:=p.discrepancy U) (by norm_num) hn p.margin_lb
    (fun _ hi _ hj => discrepancy_bound hr hn hb hc hi hj) u
  have hs : 0 < 9*(scale:ℝ)^2 := by rw [S]; norm_num
  apply nonneg_of_mul_nonneg_right _ hs
  rw [← quad_smul,decompose,quad_add,quad_add,quad_gram,add_right_comm]
  exact add_nonneg hx (sum_nonneg fun _ _ => mul_nonneg zero_le_one (sq_nonneg _))

theorem certify {g : Certificate.Grid} {l : Certificate.Table}
    (hr : p.Ready) (ht : p.inputs g l = true) (hs : Shape g l)
    (hf : Rect.floor p.shift (Rect.profile (center g l))) :
    Check (range p.n) index p.freq p.shift (Rect.profile (center g l)) p.correct := by
  simp only [inputs,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,hn⟩,ha⟩,hb⟩,hc⟩ := ht
  obtain ⟨hx,hy⟩ := hs.accurate ha
  have hu : Continuous (Rect.profile (center g l)) :=
    profile_cont ((Certificate.eval_enc 1 1 _ _ _ _ hs.2).continuous.div_const _)
  exact ⟨index_inj.injOn,low h₁ h₂,hu,hf,
    psd hr hn (hx.compress hu hb) (hy.compress (hu.mul hu) hc)⟩

end Plan
end Tangential.Spectral
