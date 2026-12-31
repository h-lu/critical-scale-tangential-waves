module
public import Proofs.Small.Trough

/-! A right secant in the valley coordinate is reached at a smaller
amplitude by the intermediate value theorem. This gives strict
positivity of the stress derivative of frequency even at the
crossing, using only Lipschitz control of the correction. -/
public noncomputable section
namespace Tangential.Small
open Galerkin Certificate.Chart Real Set Filter PeriodLaw
open scoped Topology
variable {c : Cells} (b : Frame c tau) {F : ℝ → Field} {P : Line} {t y : ℝ}

lemma reaches (ht : t ∈ seg) (hy : y ∈ Ioo (trough b t) c.lineValue) :
    ∃ u ∈ Ioo 0 t, trough b u = y := by
  have hb : Icc 0 t ⊆ seg := Icc_subset_Icc le_rfl ht.2
  apply intermediate_value_Ioo' ht.1 ((trough_cont b).mono hb)
  rw [trough_zero]
  exact hy

variable (h : ValleyPath c F P)
include h

lemma reads_k (ht : t ∈ seg) (hp : 0 < t) :
    (c.frequencyH F P ∘ c.pathStress F) (trough b t) = k b t := by
  rw [Function.comp_apply,Cells.frequencyH,Cells.lengthH,h.inv_left (trough_mem b ht hp),
    period_id b h ht hp]
  exact div_div_cancel₀ tau_pos.ne'

lemma stress_nonneg (hy : y ∈ Ioo 0 c.lineValue) : 0 ≤ deriv (c.pathStress F) y := by
  have hd := (h.differentials hy).1.differentiableAt.hasDerivAt
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [Ioo_mem_nhdsGT hy.2] with a ha
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h.stress_mono hy ⟨hy.1.trans ha.1,ha.2⟩ ha.1).le)
    (sub_nonneg.mpr ha.1.le)

lemma frequency_up (ht : t ∈ seg) (hp : 0 < t) :
    0 < deriv (c.frequencyH F P) (c.pathStress F (trough b t)) := by
  let m := ‖b.lines.sample π‖*(4+2*(√t)⁻¹)
  have hm : 0 ≤ m := by unfold m; positivity
  have hi := trough_mem b ht hp
  have hH := h.stress_bij.1 hi
  have hd := (h.frequency_analytic _ hH).differentiableAt.hasDerivAt.comp (trough b t)
    (h.differentials hi).1.differentiableAt.hasDerivAt
  have h₁ : 0 < deriv (c.frequencyH F P) (c.pathStress F (trough b t)) *
      deriv (c.pathStress F) (trough b t) := by
    refine lt_of_lt_of_le (show 0 < 1/(10*(m+1)) by positivity)
      (ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2 ?_)
    filter_upwards [Ioo_mem_nhdsGT hi.2] with z hz
    obtain ⟨u,hu,rfl⟩ := reaches b ht hz
    have hg : u ∈ seg := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    have he : |trough b t-trough b u| ≤ m*|t-u| := trough_lip b ht hp hg
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz.1.le),
      abs_of_nonneg (sub_nonneg.mpr hu.2.le)] at he
    rw [slope_def_field,reads_k b h ht hp,reads_k b h hg hu.1,
      div_le_div_iff₀ (by positivity) (sub_pos.mpr hz.1)]
    have hh := (k_falls b hg ht hu.2.le).1
    linarith only [he,hh,hu.2,mul_le_mul_of_nonneg_left hh hm]
  exact pos_of_mul_pos_left h₁ (stress_nonneg h hi)

lemma rising (ht : t ∈ seg) (hp : 0 < t) :
    Rising (c.frequencyH F P) c.HStar (c.pathStress F (trough b t)) (k b t) := by
  have hi := trough_mem b ht hp
  have hr := h.stress_bij.1 hi
  refine ⟨hr,reads_k b h ht hp,fun H hH => ?_⟩
  rcases hH.1.eq_or_lt with rfl|hlt
  · exact frequency_up b h ht hp
  have hh : H ∈ Ioo 0 c.HStar := ⟨hr.1.trans hlt,hH.2⟩
  have hm := h.inv_mem hh
  have hx : trough b t < c.invStress F H :=
    (h.stress_mono.lt_iff_lt hi hm).mp (by rwa [h.inv_right hh])
  obtain ⟨a,ha,he⟩ := reaches b ht ⟨hx,hm.2⟩
  have hz := frequency_up b h (t:=a) ⟨ha.1.le,ha.2.le.trans ht.2⟩ ha.1
  rwa [he,h.inv_right hh] at hz

end Tangential.Small
