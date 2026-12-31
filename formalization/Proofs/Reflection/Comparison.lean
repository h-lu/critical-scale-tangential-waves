module
public import Proofs.Reflection.Isometry

/-! Comparison of the two tube measures on square integrable fields. -/
@[expose] public noncomputable section
namespace Tangential.Reflection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Deformation Wall

variable {g : Geometry} {h d : ℝ} {p : Pt} {f : Field}

lemma weighted_square (b : Tube g h) (hp : p ∈ cover g h) (f : Field) :
    h * factor g h p * f (chart g h p)^2 =
      h * (factor g h p)^2 * inner g h (g.tubeField h f) (g.tubeField h f) p := by
  have ha := (factor_pos b.geo hp).ne'
  change h * factor g h p * f (chart g h p)^2 =
    h * (factor g h p)^2 * (f (chart g h p)*f (chart g h p)/factor g h p)
  field_simp

lemma square_bounds (b : Tube g h) (hp : p ∈ cover g h)
    (hd : 0 < d) (hb : d ≤ factor g h p) (f : Field) :
    let u := g.tubeField h f
    h*d^2 * inner g h u u p ≤ h * factor g h p * f (chart g h p)^2 ∧
    h * factor g h p * f (chart g h p)^2 ≤ h*4 * inner g h u u p := by
  have hn : 0 ≤ inner g h (g.tubeField h f) (g.tubeField h f) p :=
    div_nonneg (mul_self_nonneg _) (factor_pos b.geo hp).le
  rw [weighted_square b hp]
  refine ⟨mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hb 2) b.pos.le) hn,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ b.pos.le) hn⟩
  have ht := factor_upper b.geo hp
  nlinarith [factor_pos b.geo hp]

lemma compare (b : Tube g h) (hf : L g.Ω f) (hd : 0 < d)
    (hb : ∀ p ∈ cover g h, d ≤ factor g h p) :
    h*d^2 * normSq g h (g.tubeField h f) ≤ sqMass (zone g) f ∧
    sqMass (zone g) f ≤ h*4 * normSq g h (g.tubeField h f) := by
  have hi := (b.integrable (fun x => f x^2)).mp (zone_l2 b.geo hf).integrable_sq
  have hj := panel_int b.geo (b.pull_l2 hf) (b.pull_l2 hf)
  unfold sqMass normSq
  rw [b.volume_eq,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (hj.const_mul _) hi
    filter_upwards [ae_restrict_mem panel_measurable] with p hp
    exact (square_bounds b (panel_subset hp) hd (hb p (panel_subset hp)) f).1
  · apply integral_mono_ae hi (hj.const_mul _)
    filter_upwards [ae_restrict_mem panel_measurable] with p hp
    exact (square_bounds b (panel_subset hp) hd (hb p (panel_subset hp)) f).2

lemma exterior_eq {R : Field} {w : Double} (hw : g.reflectedD h R w) :
    sqMass (outside g) w.2.1 = sqMass (outside g) w.1.1 := by
  apply integral_congr_ae
  have he : ∀ᵐ x ∂μ (outside g), w.2.1 x = -w.1.1 x := hw.2.2.1
  filter_upwards [he] with x hx
  rw [hx,neg_sq]

lemma mass_sq_nonneg (S : Set Pt) (f : Field) : 0 ≤ sqMass S f :=
  integral_nonneg fun _ => sq_nonneg _

lemma mass_bound (hg : g.Admissible) :
    ∃ K : ℝ, 0 < K ∧ ∀ h R w, Setup g h R → g.reflectedD h R w →
      g.mass w.2 ≤ K * g.mass w.1 := by
  obtain ⟨d,hd,hb⟩ := factor_lower hg
  refine ⟨4/d^2 + 1,by positivity,fun h R w b hw => ?_⟩
  have h₁ := (compare b.toTube hw.1.2.1 hd (hb h)).1
  have h₂ := (compare b.toTube hw.2.1.2.1 hd (hb h)).2
  rw [b.energy_eq hw] at h₂
  have hz : sqMass (zone g) w.2.1 ≤ 4/d^2 * sqMass (zone g) w.1.1 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < d^2)]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg d),h₁]
  unfold Geometry.mass
  rw [split_mass hg hw.1.2.1,split_mass hg hw.2.1.2.1,exterior_eq hw]
  have ho := mul_nonneg (by positivity : 0 ≤ 4/d^2) (mass_sq_nonneg (outside g) w.1.1)
  linarith only [hz,ho,mass_sq_nonneg (zone g) w.1.1]

end Tangential.Reflection
