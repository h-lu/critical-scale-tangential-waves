module
public import Proofs.PowerSelect.Center

/-! Continuous periodic normal integrals over the complete tube. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

def marginal (g : Geometry) (h : ℝ) (f : Field) (y : ℝ) :=
  ∫ s in normalSet g h, f (chart g h (y,s))

lemma normal_eq (b : Tube g h) :
    normalSet g h = Ioo (-(g.r₀/h)) (g.r₀/h) := by
  ext s
  rw [mem_Ioo,← abs_lt,lt_div_iff₀ b.pos,mul_comm,← abs_of_pos b.pos,← abs_mul]
  rw [abs_of_pos b.pos]
  rfl

lemma inside (b : Tube g h) (y s : ℝ) (hs : s ∈ Icc (-(g.r₀/h)) (g.r₀/h)) :
    chart g h (y,s) ∈ g.Ω := by
  have ha := abs_le.mpr hs
  rw [le_div_iff₀ b.pos,mul_comm,← abs_of_pos b.pos,← abs_mul] at ha
  exact (facts b.geo ha).1

lemma marginal_int (b : Tube g h) (hf : ContinuousOn f g.Ω) (y : ℝ) :
    IntegrableOn (fun s => f (chart g h (y,s))) (normalSet g h) := by
  rw [normal_eq b]
  exact ((hf.comp ((chart_smooth b.geo h).continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn
    (show MapsTo _ (Icc (-(g.r₀/h)) (g.r₀/h)) g.Ω from fun s hs => inside b y s hs)
    ).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

lemma marginal_cont (b : Tube g h) (hf : ContinuousOn f g.Ω) :
    Continuous (marginal g h f) := by
  let D := g.r₀/h
  let r := fun s : ℝ => max (-D) (min s D)
  have hd := div_pos b.geo.tubular.1 b.pos
  have hr (s) : r s ∈ Icc (-D) D :=
    ⟨le_max_left _ _,max_le (neg_le_self (by exact hd.le)) (min_le_right _ _)⟩
  let w : ℝ → ℝ → ℝ := fun y s => f (chart g h (y,r s))
  have ht : Continuous w.uncurry := by
    have hc : Continuous r := continuous_const.max (continuous_id.min continuous_const)
    exact hf.comp_continuous ((chart_smooth b.geo h).continuous.comp
      (continuous_fst.prodMk (hc.comp continuous_snd))) (fun p => inside b _ _ (hr _))
  have he : marginal g h f = fun y => ∫ s in Icc (-D) D, w y s := by
    funext y
    rw [marginal,normal_eq b,← integral_Icc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [w,r,D,min_eq_left hs.2,max_eq_right hs.1]
  rw [he]
  exact continuous_parametric_integral_of_continuous ht isCompact_Icc

lemma marginal_period (hg : g.Admissible) : Function.Periodic (marginal g h f) g.ell := by
  intro y
  unfold marginal
  simp_rw [chart_period hg]

lemma marginal_nonneg (hg : g.Admissible) (hf : ∀ x ∈ g.Ω, 0 ≤ f x) (y : ℝ) :
    0 ≤ marginal g h f y :=
  setIntegral_nonneg normal_open.measurableSet fun s hs =>
    hf _ (zone_subset hg (maps hg (show (y,s) ∈ cover g h from hs)))

lemma marginal_total (b : Tube g h) (hf : IntegrableOn f g.Ω) :
    ∫ y in Ico 0 g.ell, marginal g h f y = ∫ p in panel g h, f (chart g h p) := by
  have hi := b.pull_integrable (hf.mono_set (zone_subset b.geo))
  change Integrable (f ∘ chart g h) (μ (panel g h)) at hi
  change _ = ∫ p, (f ∘ chart g h) p ∂μ (panel g h)
  rw [panel_prod] at hi ⊢
  rw [integral_prod _ hi]
  rfl

end Tangential.PowerSelect
