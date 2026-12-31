module
public import Proofs.Long.Stationary

/-! For a period diverging at zero, the absence of critical points
on an initial interval forces strictly negative slope throughout it. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {c : Cells} {F : ℝ → Field} {P : Line} {R : ℝ}

lemma slope_from_infinity (ha : AnalyticOnNhd ℝ P (Ioo 0 R))
    (ht : Tendsto P (𝓝[>] 0) atTop) (hn : ∀ t ∈ Ioo 0 R, deriv P t ≠ 0) :
    ∀ x ∈ Ioo 0 R, deriv P x < 0 := by
  intro x hx
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
    (ht.eventually (eventually_gt_atTop (P x)))).exists
  have hi : Icc u x ⊆ Ioo 0 R := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hx.2⟩
  obtain ⟨y,hy,he⟩ := mv_step (u:=P) (v:=deriv P)
    (fun t h => (ha t (hi h)).differentiableAt.hasDerivAt) hu.2
  have hd : deriv P y < 0 := neg_of_mul_neg_right
    (he ▸ (sub_neg.mpr hu' : P x - P u < 0) : (x-u)*deriv P y < 0) (sub_nonneg.mpr hu.2.le)
  by_contra! hh
  have hh' : ContinuousOn (deriv P) (Ioo 0 R) :=
    fun t h => (ha t h).deriv.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := isPreconnected_Ioo.intermediate_value (hi (Ioo_subset_Icc_self hy))
    hx hh' (show (0:ℝ) ∈ Icc _ _ from ⟨hd.le,hh⟩)
  exact hn z hz hz'

lemma ValleyPath.slope_zero (h : ValleyPath c F P) (hq : c.PulseStatement) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), deriv (c.lengthH F P) H < 0 := by
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h.regular_long hq).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT h.lines.hStar_pos)))
  have ha : AnalyticOnNhd ℝ (c.lengthH F P) (Ioo 0 R) :=
    fun x hx => h.length_analytic x (hr hx).2
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R from hR)] with x hx
  exact slope_from_infinity ha h.length_zero (fun _ ht => (hr ht).1) _ hx

end Tangential
