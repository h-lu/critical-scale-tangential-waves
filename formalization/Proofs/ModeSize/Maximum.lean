module
public import Proofs.ModeSize.Exterior
public import Proofs.Automatic.High

/-! Localization of the supremum of an ordinary mode inside a uniformly bounded normal interval. -/
@[expose] public noncomputable section
namespace Tangential.ModeSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeDecay ModePeak TubeMeasure ForcedPeak

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H J : Steps} {U F : Solutions}


lemma sup_pos (hg : g.Admissible) (hs : ContDiffOn ℝ ∞ f g.closed)
    (hn : ∃ x ∈ g.Ω, f x ≠ 0) : 0 < g.supNorm f := by
  obtain ⟨x,hx,he⟩ := hn
  exact (abs_pos.mpr he).trans_le (ForcedPeak.upper hg hs _ (subset_closure hx))

lemma potential_sign (hg : g.Admissible) (m : Homogeneous g h V f)
    (hx : x ∈ g.Ω) (hn : 0 < |f x|) (he : ∀ y ∈ g.closed, |f y| ≤ |f x|) :
    V x ≤ 0 := by
  have hd : f x ≠ 0 := abs_pos.mp hn
  have hr := hg.isOpen.mem_nhds hx
  have hs := (m.smooth.mono (subset_closure (s:=g.Ω))).continuousOn.continuousAt hr
  have hm : IsLocalMax ((f x)⁻¹ • f) x := by
    filter_upwards [hr] with y hy
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hd]
    exact (le_abs_self _).trans (divide hn ((he y (subset_closure hy)).trans_eq
      (mul_one _).symm))
  have hl := lap_nonpos (hs.const_smul (f x)⁻¹) hm
  rw [lap_smul,Pi.smul_apply,smul_eq_mul] at hl
  have ht := m.eq x hx
  rw [TubeLap.op] at ht
  have heq : V x = h^2 * ((f x)⁻¹ * lap f x) := by
    field_simp
    linarith only [ht]
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hl

lemma maximum (hg : g.Admissible) (hh : 0 < h) (hd : 0 < d)
    (m : Homogeneous g h V f) (hw : Walls g h V d C)
    (ho : Outer g h f 1) (hn : ∃ x ∈ g.Ω, f x ≠ 0) :
    ∃ p ∈ cover g h, |p.2| ≤ C/d ∧ |h*p.2| ≤ g.r₀/4 ∧
      |f (chart g h p)| = g.supNorm f := by
  obtain ⟨p,hp,ht,he⟩ := supremum hg hh one_pos ho m.smooth hn
  have hq : p ∈ cover g h := core_mem hg hp _
  have hx := zone_subset hg (maps hg hq)
  have hv := (hw.lower _ hx).trans (potential_sign hg m hx ht he)
  rw [distance hg hq,abs_mul,abs_of_pos hh,← mul_assoc,mul_right_comm,
    mul_div_cancel_right₀ _ hh.ne'] at hv
  refine ⟨p,hq,(le_div_iff₀' hd).mpr (sub_nonpos.mp hv),?_,?_⟩
  · by_contra! hr
    rw [← distance hg hq] at hr
    exact (ho _ ht he _ (subset_closure hx) hr.le).not_gt (mul_lt_of_lt_one_right ht
      (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hh)))
  obtain ⟨x,hx',he',_⟩ := attained hg m.smooth
  exact le_antisymm (ForcedPeak.upper hg m.smooth _ (subset_closure hx))
    (he'.symm.trans_le (he _ hx'))

end Tangential.ModeSize
