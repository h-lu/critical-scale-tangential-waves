module
public import Proofs.Shape.Limits

/-! Failure of the pointwise order forces a positive maximum of the
translation field in a fixed normal interval. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology
variable {W : Field} {T B : ℝ} {c : Cells}

lemma AxisOrbit.dy_half (h : AxisOrbit c W T) (s : ℝ) : dy W (s,T/2) = 0 := by
  have hd := h.cell.1.1.differentiable (by decide)
  have hp := congrFun (h.least.2.1.dy hd) (s,-(T/2))
  simp only [shift,show -(T/2)+T = T/2 by ring,h.even.odd hd] at hp
  linarith

lemma AxisOrbit.failure (h : AxisOrbit c W T) (hc : c.Lines) (hb : ∀ p, |W p| ≤ B)
    (hn : ¬ Wave c.upper W T) :
    ∃ p : Pt, p.1 ∈ Icc (-B) B ∧ p.2 ∈ Ioo 0 (T/2) ∧
      0 < dy W p ∧ dy (dy W) p = 0 := by
  have hv : ¬∀ s z, z ∈ Ioo 0 (T/2) → dy W (s,z) ≤ 0 := fun hh =>
    hn ⟨h.cell,h.least.1,h.least.2.1,h.even,hc.strict_half hc.rank_bounds h.cell
      ⟨h.least.1,h.least.2.1⟩ h.least.varies hh⟩
  push Not at hv
  obtain ⟨s,z,hz,hp⟩ := hv
  have hg := (h.cell.core hc.isUpper h.least.2.1).second
  obtain ⟨R,hR⟩ := hg.decay.small_normal hp
  have hs : |s| < R := lt_of_not_ge fun hs =>
    (hR (s,z) hs).not_ge (le_abs_self _)
  have hk := (isCompact_Icc (a:=-R) (b:=R)).prod (isCompact_Icc (a:=0) (b:=T/2))
  have hm : (s,z) ∈ Icc (-R) R ×ˢ Icc 0 (T/2) := ⟨abs_le.mp hs.le,Ioo_subset_Icc_self hz⟩
  obtain ⟨p,hm',hmax⟩ := hk.exists_isMaxOn ⟨_,hm⟩ hg.smooth.continuous.continuousOn
  have ha : dy W (s,z) ≤ dy W p := hmax hm
  have hp' := hp.trans_le ha
  have hs' : |p.1| < R := lt_of_not_ge fun he => (hR p he).not_ge (ha.trans (le_abs_self _))
  have ht : p.2 ∈ Ioo 0 (T/2) := by
    rcases hm'.2.1.eq_or_lt with he|hl
    · exact (hp'.ne (by rw [← Prod.mk.eta (p:=p),← he,h.even.dy_zero (h.cell.1.1.differentiable (by decide))])).elim
    rcases hm'.2.2.eq_or_lt with he|hu
    · exact (hp'.ne (by rw [← Prod.mk.eta (p:=p),he,h.dy_half])).elim
    exact ⟨hl,hu⟩
  have hl := hmax.isLocalMax (prod_mem_nhds (Icc_mem_nhds (abs_lt.mp hs').1 (abs_lt.mp hs').2)
    (Icc_mem_nhds ht.1 ht.2))
  have hn := lap_nonpos hg.smooth.continuous.continuousAt hl
  rw [h.cell.lap_dy_eq hc.isUpper] at hn
  have hh : c.upper p.1 ≤ W p := le_of_not_gt (fun e =>
    hn.not_gt (mul_pos (mul_pos (by norm_num) (sub_pos.mpr e)) hp'))
  have hh' := (hc.isUpper.above p.1).le.trans (hh.trans ((le_abs_self _).trans (hb _)))
  refine ⟨p,abs_le.mp hh',ht,hp',?_⟩
  have h1 : IsLocalMax (fun z => dy W (p.1,z)) p.2 :=
    (show Tendsto (fun z => (p.1,z)) (𝓝 p.2) (𝓝 p) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl
  exact h1.hasDerivAt_eq_zero (slice_y hg.diff p)

end Tangential
