module
public import Proofs.Variational

/-! Change the origin of integration for a cylinder, allowing functions
which are only integrable on a single period. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
variable {T a b : ℝ} {f : Field}

lemma Period.rebase (hp : Period f T) (ht : 0 < T)
    (hi : IntegrableOn f (belt a (a+T))) (b : ℝ) :
    IntegrableOn f (belt b (b+T)) ∧
    (∫ x in belt b (b+T), f x) = ∫ x in belt a (a+T), f x := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico ht b a
  let d := b - n • T
  have ha : a ≤ d := hn.1
  have hb : d ≤ a+T := hn.2.le
  have hc : a+T ≤ d+T := add_le_add_left ha _
  have hl : IntegrableOn f (belt a d) := hi.mono_set
    (fun _ h => ⟨h.1,h.2.trans hb⟩)
  have hr : IntegrableOn f (belt d (a+T)) := hi.mono_set
    (fun _ h => ⟨ha.trans_lt h.1,h.2⟩)
  have hu := (belt_integrable f a d (-T)).mpr hl
  have hv := belt_integral f a d (-T)
  have he : Tangential.shift f (-T) = f := by simpa [Period] using hp.smul_int (-1)
  rw [he,sub_neg_eq_add,sub_neg_eq_add] at hu hv
  have hj := hr.union hu
  rw [belt_union hb hc] at hj
  have hn' := (belt_integrable f d (d+T) (-(n • T))).mpr hj
  have hk := belt_integral f d (d+T) (-(n • T))
  have he' : Tangential.shift f (-(n • T)) = f := by rw [← neg_smul]; exact hp.smul_int _
  rw [he',show d - -(n • T) = b by unfold d; abel,
    show d+T - -(n • T) = b+T by unfold d; abel] at hn' hk
  refine ⟨hn',hk.trans ?_⟩
  rw [← belt_union hb hc,← belt_union ha hb,setIntegral_union (belt_disjoint ..)
    (belt_meas ..) hr hu,setIntegral_union (belt_disjoint ..) (belt_meas ..) hl hr,hv,add_comm]

lemma Period.from_slab (hp : Period f T) (ht : 0 < T) (hi : IntegrableOn f (slab T)) (a : ℝ) :
    IntegrableOn f (belt a (a+T)) ∧ (∫ x in belt a (a+T), f x) = ∫ x in slab T, f x := by
  have h : IntegrableOn f (belt 0 (0+T)) := by rwa [zero_add,IntegrableOn,belt_open]
  simpa only [zero_add,belt_open] using hp.rebase ht h a

lemma Period.to_slab (hp : Period f T) (ht : 0 < T) (hi : IntegrableOn f (belt a (a+T))) :
    IntegrableOn f (slab T) ∧ (∫ x in slab T, f x) = ∫ x in belt a (a+T), f x := by
  simpa only [zero_add,IntegrableOn,belt_open] using hp.rebase ht hi 0

lemma Period.shift_int (hp : Period f T) (ht : 0 < T) (hi : IntegrableOn f (slab T)) (a : ℝ) :
    IntegrableOn (Tangential.shift f a) (slab T) ∧ (∫ x in slab T, Tangential.shift f a x) = ∫ x in slab T, f x := by
  obtain ⟨hj,he⟩ := hp.from_slab ht hi a
  have hi' := (belt_integrable f a (a+T) a).mpr hj
  have he' := (belt_integral f a (a+T) a).trans he
  simpa only [sub_self,add_sub_cancel_left,IntegrableOn,belt_open] using And.intro hi' he'

lemma Period.shift_l2 (hp : Period f T) (ht : 0 < T) (hi : L2Cell (some T) f)
    (hm : AEStronglyMeasurable f volume) (a : ℝ) : L2Cell (some T) (Tangential.shift f a) := by
  have hq : Period (fun x => f x^2) T := by simp only [sq]; exact hp.mul hp
  have hj := hq.from_slab ht hi.integrable_sq a
  have he : MemLp f 2 (volume.restrict (belt a (a+T))) := by
    exact (memLp_two_iff_integrable_sq hm.restrict).mpr hj.1
  have hu := he.comp_measurePreserving ((move_preserving a).restrict_preimage (belt_meas a (a+T)))
  rw [belt_preimage,sub_self,add_sub_cancel_left,belt_open] at hu
  exact hu

end Tangential

