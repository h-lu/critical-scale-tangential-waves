module
public import Proofs.Limit.Uniform

/-! Control a compactly supported test on the cover by finitely many periods. -/
public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology
variable {f g : Field} {T : ℝ} {F : ℕ → Field}

lemma Period.belt_nat (h : Period f T) (ht : 0 < T) (hi : IntegrableOn f (slab T))
    (n : ℕ) : IntegrableOn f (belt 0 (n*T)) ∧
    (∫ x in belt 0 (n*T), f x) = n * ∫ x in slab T, f x := by
  have hh : IntegrableOn f (belt 0 T) := by rwa [IntegrableOn,belt_open]
  induction n with
  | zero => simp [belt]
  | succ n ih =>
    have he := belt_integral f 0 T (-((n:ℝ)*T))
    have hj := (belt_integrable f 0 T (-((n:ℝ)*T))).mpr hh
    have hp : Tangential.shift f (-((n:ℝ)*T)) = f := by
      rw [show -((n:ℝ)*T) = (-(n:ℤ)) • T by simp [zsmul_eq_mul]]
      exact h.smul_int _
    rw [hp,zero_sub,neg_neg,sub_neg_eq_add,add_comm T] at he hj
    rw [Nat.cast_succ,add_mul,one_mul,← belt_union (by positivity : 0 ≤ (n:ℝ)*T)
      (le_add_of_nonneg_right ht.le)]
    refine ⟨ih.1.union hj,?_⟩
    rw [setIntegral_union (belt_disjoint ..) (belt_meas ..) ih.1 hj,ih.2,he,belt_open,add_mul,one_mul]

lemma Period.belt_both (h : Period f T) (ht : 0 < T) (hi : IntegrableOn f (slab T))
    (n : ℕ) : IntegrableOn f (belt (-(n*T)) (n*T)) ∧
    (∫ x in belt (-(n*T)) (n*T), f x) = 2*n * ∫ x in slab T, f x := by
  obtain ⟨hh,he⟩ := h.belt_nat ht hi n
  have hj := (belt_integrable f 0 (n*T) (n*T)).mpr hh
  have hk := belt_integral f 0 (n*T) (n*T)
  have hp : Tangential.shift f ((n:ℝ)*T) = f := by
    simpa only [zsmul_eq_mul,Int.cast_natCast] using (show Tangential.shift f ((n:ℤ) • T) = f from h.smul_int _)
  rw [hp,zero_sub,sub_self] at hj hk
  rw [← belt_union (by exact neg_nonpos.mpr (by positivity)) (by positivity : (0:ℝ) ≤ n*T)]
  refine ⟨hj.union hh,?_⟩
  rw [setIntegral_union (belt_disjoint ..) (belt_meas ..) hj hh,hk,he]
  ring

lemma Period.sq_belt (h : Period f T) (ht : 0 < T) (hi : L2Cell (some T) f) (hc : Continuous f) (n : ℕ) :
    MemLp f 2 (volume.restrict (belt (-(n*T)) (n*T))) ∧
    (∫ x in belt (-(n*T)) (n*T), f x ^ 2) = 2*n * massNorm (some T) f ^ 2 := by
  have hh : Period (fun x => f x^2) T := by simp only [sq]; exact h.mul h
  obtain ⟨hk,he⟩ := hh.belt_both ht hi.integrable_sq n
  rw [massNorm_sq,pair_self]
  refine ⟨(memLp_two_iff_integrable_sq ?_).mpr hk,he⟩
  exact hc.aestronglyMeasurable

end Tangential

