module
public import Proofs.Turns.Avoid

/-! A continuous phase that crosses every integer upwards can meet an integer only once. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


def Cross (f : Line) (a : ℝ) := ∀ y, f y = a →
  ∀ᶠ x in 𝓝[≠] y, 0 < (x-y)*(f x-f y)

lemma Cross.right (hc : Cross f a) (he : f x = a) : ∀ᶠ t in 𝓝[>] x, a < f t := by
  filter_upwards [(hc x he).filter_mono (nhdsGT_le_nhdsNE x),self_mem_nhdsWithin] with t ht hx
  rw [← he]
  exact sub_pos.mp (pos_of_mul_pos_right ht (sub_pos.mpr hx).le)

lemma Cross.left (hc : Cross f a) (he : f x = a) : ∀ᶠ t in 𝓝[<] x, f t < a := by
  filter_upwards [(hc x he).filter_mono (nhdsLT_le_nhdsNE x),self_mem_nhdsWithin] with t ht hx
  rw [← he]
  by_contra! h
  exact ht.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt hx)) (sub_nonneg.mpr h))

lemma Cross.stays (hc : Cross f a) (hf : Continuous f) (hxy : x ≤ y) (hx : a < f x) :
    a < f y := by
  by_contra! h
  have hk : IsCompact (Icc x y ∩ f ⁻¹' Iic a) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨z,⟨⟨hxz,hzy⟩,hz⟩,hm⟩ := hk.exists_isLeast ⟨y,⟨hxy,le_rfl⟩,h⟩
  change f z ≤ a at hz
  have hz' : x < z := hxz.lt_of_ne (by rintro rfl; exact hx.not_ge hz)
  have hh : ∀ᶠ t in 𝓝[<] z, f t < a := by
    rcases hz.eq_or_lt with he|he
    · exact hc.left he
    exact (hf.continuousWithinAt.tendsto).eventually (gt_mem_nhds he)
  obtain ⟨t,ht,ht'⟩ := (hh.and (Ico_mem_nhdsLT hz')).exists
  exact ht'.2.not_ge (hm ⟨⟨ht'.1,ht'.2.le.trans hzy⟩,ht.le⟩)

lemma Cross.rise (hc : Cross f a) (hf : Continuous f) (hxy : x < y) (hx : a ≤ f x) :
    a < f y := by
  rcases hx.eq_or_lt with he|he
  · obtain ⟨t,ht,ht'⟩ := ((hc.right he.symm).and (Ioc_mem_nhdsGT hxy)).exists
    exact hc.stays hf ht'.2 ht
  exact hc.stays hf hxy.le he

lemma Cross.unique (hc : Cross f a) (hf : Continuous f) (hx : f x = a) (hy : f y = a) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((hc.rise hf h hx.ge).ne hy.symm).elim
  · exact h
  exact ((hc.rise hf h hy.ge).ne hx.symm).elim

end Tangential.Turns
