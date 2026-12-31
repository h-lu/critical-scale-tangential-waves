module
public import Proofs.SectionCut.Unit

/-! Local smooth limits of the cut, normalized and weighted sections on arbitrary moving windows. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

open SmoothLimit
variable {g : Geometry} {F G : Solutions} {h z : Steps} {r : Field} {a b : ℝ}

lemma jac_limit (hg : g.Admissible) (hh : Tendsto h atTop (𝓝 0)) (p : ℕ → Pt) :
    Tendsto (fun n => jac g (h n) (p n)) atTop (𝓝 1) := by
  obtain ⟨C,hC,hb⟩ := (curvature_reg hg).bounds 0
  simp only [iteratedDeriv_zero] at hb
  have hd := (hh.sqrt.const_mul C).mul_const 4
  rw [Real.sqrt_zero,mul_zero,zero_mul] at hd
  have hl : Tendsto (fun n => deviation g (h n) (p n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hd
    change |deviation g (h n) (p n)| ≤ C * √(h n) * 4
    rw [deviation,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hb _) (sqrt_nonneg _))
      (clip_bound _) (abs_nonneg _) (by positivity)
  simpa only [add_zero,Real.sqrt_one] using! (hl.const_add 1).sqrt

lemma unitize_limit (ha : 0 < a) (hf : Control (-a) F) (hh : Tendsto h atTop (𝓝 0))
    (hl : Points F r) (hu : ∀ z, proj r r z = 1) :
    Points (fun n => unitize (cut (h n) (F n))) r := by
  intro p
  have hx : Points (fun n => shift (F n) p.2) (shift r p.2) := fun x => hl _
  have ht := mass_limit ha (hf.move id (fun _ => p.2)) hh hx (fun y => hu (y+p.2))
  simp only [id,← cut_shift,size_shift] at ht
  have hk := (ht.inv₀ one_ne_zero).mul (cut_limit hh hl p)
  rw [inv_one,one_mul] at hk
  exact hk

lemma weighted_limit (hg : g.Admissible) (ha : 0 < a) (hf : Control (-a) F)
    (hh : Tendsto h atTop (𝓝 0)) (hl : Points (fun n => shift (F n) (z n)) r)
    (hu : ∀ t, proj r r t = 1) (he : ∀ᶠ n in atTop, G n = finish g (h n) (F n))
    (hb : 0 < b) (hG : Control (-b) G) : LocalSmooth (fun n => shift (G n) (z n)) r := by
  have ht := unitize_limit ha (hf.move id z) hh hl hu
  refine ((hG.move id z).bounded (neg_nonpos.mpr hb.le)).limit (fun p => ?_)
  have hm := (jac_limit hg hh (fun n => (p.1,p.2+z n))).mul (ht p)
  rw [one_mul] at hm
  apply hm.congr'
  filter_upwards [he] with n hn
  rw [id,hn]
  rfl

end Tangential.SectionCut
