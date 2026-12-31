module
public import Proofs.TubeMeasure.Cover

/-! Two-sided bounds for the arclength factor on the entire closed normal band. -/
@[expose] public noncomputable section
namespace Tangential.TubeMeasure
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Arc

variable {g : Geometry} {h : ℝ} {p : Pt}

lemma factor_upper (hg : g.Admissible) (hp : p ∈ cover g h) : factor g h p < 2 := by
  have he : |-(h*p.2)| ≤ g.r₀ := by rw [abs_neg]; exact le_of_lt hp
  have ht := (facts (y:=p.1) hg he).2.2.2.1
  unfold factor
  linarith only [ht]

lemma lower (hg : g.Admissible) :
    ∃ d > 0, ∀ y r, |r| ≤ g.r₀ → d ≤ 1+g.curvature y*r := by
  let K := Icc 0 g.ell ×ˢ Icc (-g.r₀) g.r₀
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty :=
    ⟨(0,0),⟨le_rfl,hg.length.le⟩,neg_nonpos.mpr hg.tubular.1.le,hg.tubular.1.le⟩
  have hc : Continuous (fun p : Pt => 1+g.curvature p.1*p.2) :=
    continuous_const.add ((hg.frame.curvature_cont.comp continuous_fst).mul continuous_snd)
  obtain ⟨p,hp,hm⟩ := hk.exists_isMinOn hn hc.continuousOn
  refine ⟨_,(facts hg (y:=p.1) (abs_le.mpr hp.2)).2.2.2.1,fun y r hr => ?_⟩
  obtain ⟨z,hz,_,he⟩ := hg.frame.reduce_both y
  rw [← he]
  exact hm (show (z,r) ∈ K from ⟨hz,abs_le.mp hr⟩)

lemma factor_lower (hg : g.Admissible) :
    ∃ d > 0, ∀ h p, p ∈ cover g h → d ≤ factor g h p := by
  obtain ⟨d,hd,hh⟩ := lower hg
  exact ⟨d,hd,fun h p hp => by rw [factor,mul_assoc]; exact hh _ _ (le_of_lt hp)⟩

lemma factor_abs (hg : g.Admissible) (hp : p ∈ cover g h) : |factor g h p| ≤ 2 := by
  rw [abs_of_pos (factor_pos hg hp)]
  exact (factor_upper hg hp).le

lemma panel_volume (b : Tube g h) : volume (panel g h) < ⊤ := by
  have he : panel g h ⊆ Icc 0 g.ell ×ˢ Icc (-(g.r₀/h)) (g.r₀/h) := by
    intro p hp
    refine ⟨Ico_subset_Icc_self hp.1,abs_le.mp ?_⟩
    rw [le_div_iff₀ b.pos,mul_comm,← abs_of_pos b.pos,← abs_mul]
    exact le_of_lt hp.2
  exact (measure_mono he).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top

end Tangential.TubeMeasure
