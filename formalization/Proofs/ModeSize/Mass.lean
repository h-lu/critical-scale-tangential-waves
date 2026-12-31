module
public import Proofs.ModeSize.Ball

/-! Explicit comparisons of the supremum and L² norm at the physical scale. -/
@[expose] public noncomputable section
namespace Tangential.ModeSize
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall ModeDecay ModePeak TubeMeasure ForcedPeak

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {h a B C d D M L K k r δ : ℝ}
  {u v f V R : Field} {p q x : Pt} {H J : Steps} {U F : Solutions}


def unitVolume := volume.real (Metric.ball (0:Pt) 1)

lemma unit_pos : 0 < unitVolume := ENNReal.toReal_pos
  (Metric.measure_ball_pos volume _ one_pos).ne'
  (measure_lt_top_mono Metric.ball_subset_closedBall (isCompact_closedBall _ _).measure_lt_top).ne

lemma mass_sq (g : Geometry) (f : Field) : l2Norm g.Ω f ^ 2 = sqMass g.Ω f :=
  sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma mass_upper (hg : g.Admissible) (hs : ContDiffOn ℝ ∞ f g.closed) :
    l2Norm g.Ω f ≤ (√(volume.real g.Ω)+1)*g.supNorm f := by
  obtain ⟨p,_,he,hm⟩ := attained hg hs
  have hp := (abs_nonneg _).trans_eq he
  have hq := (domain hg).mass hs.continuousOn
  have hi := (domain hg).integrable_cont (u:=fun _ => g.supNorm f ^ 2) continuousOn_const
  have hb := setIntegral_mono_on hq.integrable_sq hi hg.isOpen.measurableSet fun x hx =>
    show f x ^ 2 ≤ g.supNorm f ^ 2 by
      rw [← he,← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hm x (subset_closure hx)) 2
  rw [setIntegral_const,smul_eq_mul] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mass_sq,mul_pow,sq_sqrt (show 0 ≤ volume.real g.Ω from ENNReal.toReal_nonneg)]
  exact hb

lemma mass_lower (hg : g.Admissible) (hh : 0 < h) (hs : ContDiffOn ℝ ∞ f g.closed)
    (hr : 0 < r) (hi : ∀ y ∈ Metric.closedBall x (r*h),
        y ∈ g.Ω ∧ g.supNorm f / 4 ≤ |f y|) :
    h*g.supNorm f ≤ (4/(r*√unitVolume)) * l2Norm g.Ω f := by
  let E := Metric.closedBall x (r*h)
  have ht : E ⊆ g.Ω := fun y hy => (hi y hy).1
  have hc := ((domain hg).integrable_cont (u:=fun _ => (g.supNorm f / 4)^2)
    continuousOn_const).mono_set ht
  have hf : IntegrableOn (fun x => f x ^ 2) g.Ω := ((domain hg).mass hs.continuousOn).integrable_sq
  have hp := (abs_nonneg _).trans (ForcedPeak.upper hg hs _ (subset_closure
    (ht (Metric.mem_closedBall_self (mul_pos hr hh).le))))
  have hb := setIntegral_mono_on hc (hf.mono_set ht) Metric.isClosed_closedBall.measurableSet
    (fun y hy => (pow_le_pow_left₀ (by positivity) (hi y hy).2 2).trans_eq (sq_abs _))
  have he := hb.trans (setIntegral_mono_set hf
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @ht _))
  change (∫ _ in E, (g.supNorm f/4)^2) ≤ sqMass g.Ω f at he
  rw [setIntegral_const,smul_eq_mul,show E = _ from rfl,
    Measure.addHaar_real_closedBall volume _ (mul_pos hr hh).le] at he
  have hv := unit_pos
  have hl : 0 ≤ l2Norm g.Ω f := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (4 / _),div_pow,mul_pow r,sq_sqrt hv.le,mass_sq,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  simp only [Pt,Module.finrank_prod,Module.finrank_self] at he
  unfold unitVolume
  linarith only [he]

theorem uniform (hg : g.Admissible) (hd : 0 < d) (hC : 0 < C) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {V f}, Homogeneous g h V f → Walls g h V d C →
      (∃ x ∈ g.Ω, f x ≠ 0) → h*g.supNorm f ≤ D*l2Norm g.Ω f := by
  obtain ⟨K,hK,hk⟩ := ModeChart.near hg (by norm_num : (0:ℝ) < 2)
  have hr := Automatic.fraction_pos (show 0 < C*(1+(C/d+K)) by positivity)
  have hv := unit_pos
  refine ⟨4/(Automatic.fraction (C*(1+(C/d+K)))*√unitVolume),by positivity,?_⟩
  filter_upwards [hk,outer hg hd C one_pos,Wall.Jet.small_one] with h hs ho hh V f m hw hn
  obtain ⟨x,hx⟩ := ball_bound hg hh.1 hd hC hK hs m hw (ho m hw) hn
  exact mass_lower hg hh.1 m.smooth hr hx

end Tangential.ModeSize
