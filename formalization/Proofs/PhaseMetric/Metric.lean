module
public import Proofs.PhaseMetric.Cut

/-! The actual metric agrees to all orders with the affine formal metric in the multiplier estimates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMetric
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseUpper PhaseBuild PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {F G J : ℝ → Profile} {K L : ℝ → Speed} {p : Point} {k : Point → ℝ}

variable {D : Domain WPoint} {ζ : Line} {r R : ℝ}

abbrev strip := PhaseWindow.window

def deviation (g : Geometry) : ℝ → Profile := fun t x => t * (bend g (param x)*normal x)

lemma affine (g : Geometry) : formalA g = 1 + deviation g := by
  funext t x
  rfl

lemma deviation_bound (hg : g.Admissible) (I : ℝ) :
    Moderate (strip I) 0 (deviation g) := by
  have hb : Bounded (strip I) 0 (fun _ => bend g ∘ param) := by
    have hd := (SectionCut.curvature_reg hg).smooth
    exact periodic hg (fun _ _ => by unfold bend; fun_prop)
      (fun p => by simp only [bend,translated,hg.frame.curvature_period _])
  exact (parameter (strip I)).moderate.mul (hb.moderate.mul (position rfl))

variable (d : Built g c A I)

lemma actual : d.approx.metric g = 1 + deviation g * mask d.ξ := by
  funext t x
  change 1+x.1*g.curvature x.2.1*t*x.2.2.1*d.ξ (√t*x.2.2.1) =
    1+t*(x.1*g.curvature x.2.1*x.2.2.1)*d.ξ (√t*x.2.2.1)
  ring

lemma bound : Moderate (strip I) 0 (d.approx.metric g) := by
  rw [actual]
  exact (const _ 1).moderate.add
    ((deviation_bound d.geo I).mul (mask_bound d.outer _).moderate)

lemma lower : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ (strip I).set t,
    1/2 ≤ d.approx.metric g t x := by
  filter_upwards [d.valid] with t ht x hx
  exact ht.2.2.2 x (by
    rw [abs_of_nonneg hx.1.1]
    exact hx.1.2.trans (by norm_num))

lemma inverse : Moderate (strip I) 0 (d.approx.metric g)⁻¹ :=
  (bound d).inv (lower d)

lemma error (n : ℕ) : Moderate (strip I) n (d.approx.metric g - formalA g) := by
  rw [actual,affine,add_sub_add_left_eq_sub,
    show deviation g * mask d.ξ - deviation g = deviation g * (mask d.ξ - 1) by ring]
  simpa only [zero_add] using (deviation_bound d.geo I).mul
    (mask_error d.outer one_pos I n)

end Tangential.PhaseMetric
