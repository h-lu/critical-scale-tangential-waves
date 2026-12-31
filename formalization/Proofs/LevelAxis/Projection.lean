module
public import Proofs.LevelSplit.Compare

/-! The normal moment is bounded from the physical mass space to the scalar mass space. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

variable {g : Geometry} {h a y : ℝ} {R f u : Field} {w : Double} {v : Jet}
  {x : graph g.Ω}

abbrev Y (g : Geometry) := volume.restrict (Ico (0:ℝ) g.ell)

variable (b : Setup g h R)
include b

lemma fiber_bound (hf : Fiber g h y f) :
    g.sectionPair h f R y ^ 2 ≤ g.sectionPair h f f y := by
  let q := g.sectionPair h f R y
  have hh : 0 ≤ g.sectionPair h f f y - 2*q*g.sectionPair h f R y + q^2*g.sectionPair h R R y := by
    have h₁ := fiber_int b.geo hf hf
    have h₂ := (fiber_int b.geo hf (b.fiber y)).const_mul (2*q)
    have h₃ := (fiber_int b.geo (b.fiber y) (b.fiber y)).const_mul (q^2)
    have h₄ : Integrable (fun s => Reflection.inner g h f f (y,s) -
        2*q * Reflection.inner g h f R (y,s)) (ν g h) := h₁.sub h₂
    rw [fiber_eq,fiber_eq,fiber_eq,← integral_const_mul,← integral_const_mul,
      ← integral_sub h₁ h₂,← integral_add h₄ h₃]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem normal_open.measurableSet] with s hs
    have hp := factor_pos b.geo (show (y,s) ∈ cover g h from hs)
    refine (div_nonneg (sq_nonneg (f (y,s)-q*R (y,s))) hp.le).trans_eq ?_
    unfold Reflection.inner
    ring
  rw [b.unit y] at hh
  unfold q at hh
  linarith only [hh]

lemma panel_bound (hf : L g.Ω f) :
    MemLp (g.projected h R f) 2 (Y g) ∧
    (∫ y, g.projected h R f y ^ 2 ∂Y g) ≤ normSq g h (g.tubeField h f) := by
  have ha := (TubeWeak.integrable b hf (TubeLap.base b)).aestronglyMeasurable
  have hp : ∀ᵐ y ∂Y g, g.projected h R f y ^ 2 ≤
      g.sectionPair h (g.tubeField h f) (g.tubeField h f) y :=
    (b.toTube.fibers hf).mono fun _ hy => fiber_bound b hy
  have ht := b.toTube.pull_l2 hf
  have hi : Integrable (g.sectionPair h (g.tubeField h f) (g.tubeField h f)) (Y g) := by
    have hh := panel_int b.geo ht ht
    rw [panel_prod] at hh
    exact hh.integral_prod_left
  have hq : Integrable (fun y => g.projected h R f y ^ 2) (Y g) :=
    hi.mono_nonneg (ha.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hp
  rw [b.norm_eq ht]
  exact ⟨(memLp_two_iff_integrable_sq ha).mpr hq,integral_mono_ae hq hi hp⟩

lemma mass_bound {d : ℝ} (hd : 0 < d) (hb : ∀ p ∈ cover g h, d ≤ factor g h p)
    (hf : L g.Ω f) :
    h*d^2 * (∫ y, g.projected h R f y ^ 2 ∂Y g) ≤ sqMass g.Ω f := by
  rw [split_mass b.geo hf]
  exact (mul_le_mul_of_nonneg_left (panel_bound b hf).2
    (mul_nonneg b.pos.le (sq_nonneg d))).trans (((Reflection.compare b.toTube hf hd hb).1).trans
      (le_add_of_nonneg_right (mass_sq_nonneg _ _)))

end Tangential.LevelAxis
