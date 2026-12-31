module
public import Proofs.PowerSelect.Density

/-! Retention of initial mass in the tube and upper bounds on the period averages. -/
@[expose] public noncomputable section
namespace Tangential.PowerSelect
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection LevelPower Wall
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field}
  {c : Cells} {A : ℝ → Field} {B t C : ℝ} {H E : Steps} {U F : Solutions}
  {X Y : ℕ → Solutions} {P : ℕ → ℕ → Line}

variable {D : ℝ}

def massLine (g : Geometry) (h : ℝ) (f : Field) :=
  marginal g h (fun x => f x ^ 2)

lemma retained (hg : g.Admissible) (hu : g.Solution h u)
    (ht : 0 < t) (hw : Confining g h u k t) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hc : Controlled g h u k d f) (hm : sqMass g.Ω f = 1) (hs : 2*d*h ≤ t*g.r₀) :
    1/2 ≤ sqMass (zone g) f := by
  have hh := hu.1
  have hr := hg.tubular.1
  have hl := (domain hg).mass hf.continuousOn
  have hb : t*g.r₀/h * sqMass (outside g) f ≤ d := by
    have hs' : outside g ⊆ g.Ω := fun _ hx => hx.1
    rw [sqMass,← integral_const_mul]
    refine le_trans (setIntegral_mono_on ((outside_l2 hl).integrable_sq.const_mul _)
      ((energy_integral hg hu hf k).1.mono_set hs') (outside_measurable hg) ?_)
      (subset_bound hs' hg hu ht hw hf hc)
    intro x hx
    apply le_trans _ (lower_density hw _ x hx.1)
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_add_of_nonneg_of_le zero_le_one (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx.2 ht.le) hh.le)
  rw [split_mass hg hl] at hm
  have hc' : sqMass (outside g) f ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < t*g.r₀/h by positivity)
    exact hb.trans (by rw [mul_one_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),
      le_div_iff₀ hh]; nlinarith only [hs])
  linarith only [hc',hm]

lemma mass_avg (b : Tube g h) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hm : 1/2 ≤ sqMass (zone g) f) :
    1 ≤ 4*h * ∫ y in Ico 0 g.ell, massLine g h f y := by
  have hi := ((domain b.geo).mass hf.continuousOn).integrable_sq
  have hz := (zone_l2 b.geo ((domain b.geo).mass hf.continuousOn)).integrable_sq
  have hu : sqMass (zone g) f ≤ 2*h * ∫ y in Ico 0 g.ell, massLine g h f y := by
    rw [sqMass,b.volume_eq,massLine,marginal_total b hi,← integral_const_mul]
    refine setIntegral_mono_on ((b.integrable _).mp hz)
      ((b.pull_integrable hz).const_mul _) panel_measurable fun p hp => ?_
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (factor_upper b.geo (panel_subset hp)).le b.pos.le).trans_eq (mul_comm _ _)) (sq_nonneg _)
  linarith only [hm,hu]

def levelLine (g : Geometry) (h : ℝ) (u : Field) (k : ℝ) (f : Field) :=
  marginal g h (energy g h u k f)

lemma level_avg (hg : g.Admissible) (hu : g.Solution h u)
    (ht : 0 < t) (hw : Confining g h u k t) (hf : ContDiffOn ℝ ∞ f g.closed)
    (hc : Controlled g h u k d f) (hb : ∀ p ∈ cover g h, D ≤ factor g h p) :
    h*D * (∫ y in Ico 0 g.ell, levelLine g h u k f y) ≤ d := by
  have b : Tube g h := ⟨hg,hu.1⟩
  have hi := (energy_integral hg hu hf k).1
  have hz := hi.mono_set (zone_subset hg)
  refine le_trans ?_ (subset_bound (zone_subset hg) hg hu ht hw hf hc)
  rw [levelLine,marginal_total b hi,← integral_const_mul,b.volume_eq]
  refine setIntegral_mono_on ((b.pull_integrable hz).const_mul _) ((b.integrable _).mp hz)
    panel_measurable fun p hp => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb p (panel_subset hp)) hu.1.le)
    (energy_nonneg hg hu.1 ht hw f _ (zone_subset hg (maps hg (panel_subset hp))))

end Tangential.PowerSelect
