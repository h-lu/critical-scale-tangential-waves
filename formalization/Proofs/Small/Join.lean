module
public import Proofs.Small.Motion

/-! At the exact crossing, comparison with the first trial is
within one quarter of its verified spectral margin. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart Real Set
variable {c : Cells} (b : Frame c tau) {t : ℝ}

lemma cross_seg (h : t ∈ Ioo (193/1000:ℝ) (195/1000)) : t ∈ seg :=
  ⟨by linarith only [h.1],by linarith only [h.2]⟩

lemma cross_root (h : t ∈ Ioo (193/1000:ℝ) (195/1000)) : |√t-44/100| ≤ 4/1000 := by
  have ha : 436/1000 ≤ √t := (le_sqrt (by norm_num) (cross_seg h).1).mpr (by linarith only [h.1])
  have hd : √t ≤ 444/1000 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [h.2]⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hd]

lemma joint (h : t ∈ Ioo (193/1000:ℝ) (195/1000)) :
    dist (angular b t) (Certificate.p00.legal.curve (-1)) ≤ 1/10/4 := by
  have ht := cross_seg h
  have hu : 194/1000 ∈ seg := by norm_num [seg]
  have hd : |t-194/1000| ≤ 1/1000 := abs_le.mpr
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have he : ‖b.B (evenPart b t)-b.B (X b (194/1000))‖ ≤ 2/1000 := by
    have hh : ‖b.B (X b t)-b.B (X b (194/1000))‖ ≤ 1/1000 :=
      (verifiedX.B_lip b ht hu).trans hd
    have hs := (tri_le.mp (solution b ht).bound).1
    unfold rad at hs
    rw [evenPart,map_add,add_sub_right_comm]
    exact (norm_add_le ..).trans ((add_le_add hh (sup3 b _)).trans (by linarith only [hs]))
  have ho : ‖b.B (oddPart b t)-b.B (Y b (194/1000))‖ ≤ 2/1000 := by
    have hh : ‖b.B (Y b t)-b.B (Y b (194/1000))‖ ≤ 1/1000 :=
      (verifiedY.B_lip b ht hu).trans hd
    have hs := (tri_le.mp (solution b ht).bound).2.1
    unfold rad at hs
    rw [oddPart,map_add,add_sub_right_comm]
    exact (norm_add_le ..).trans ((add_le_add hh (sup3 b _)).trans (by linarith only [hs]))
  let a := b.B (X b (194/1000)) + (44/100:ℝ) • b.B (Y b (194/1000))
  have hh : ‖angular b t-a‖ ≤ 12/1000 := by
    unfold a
    rw [angular_eq,add_sub_add_comm,show
      √t • b.B (oddPart b t) - (44/100:ℝ) • b.B (Y b (194/1000)) =
        √t • (b.B (oddPart b t)-b.B (Y b (194/1000))) +
          (√t-44/100) • b.B (Y b (194/1000)) by
            ext; simp only [sub_apply,add_apply,_root_.smul_apply,smul_eq_mul]; ring]
    refine (norm_add_le ..).trans ((add_le_add he (norm_add_le ..)).trans ?_)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add le_rfl (add_le_add (mul_le_mul (sqrt_le_one ht) ho
      (norm_nonneg _) zero_le_one) (mul_le_mul (cross_root h) (Y_size b hu)
        (norm_nonneg _) (by norm_num)))).trans (by norm_num)
  rw [dist_eq_norm,← sub_add_sub_cancel (angular b t) a]
  exact (norm_add_le ..).trans ((add_le_add hh (join_bound b)).trans (by norm_num))

end Tangential.Small
