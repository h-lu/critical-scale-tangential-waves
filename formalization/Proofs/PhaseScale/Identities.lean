module
public import Proofs.PhaseScale.Pair

/-! Scaling of the linear operator, the flux variation and the sine gauge. -/
@[expose] public noncomputable section
namespace Tangential.PhaseScale
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhasePath PhaseOrbit PhaseScalar PhaseSolve PhaseModel
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line} {Z : Pt} {j α s r : ℝ}
  {p q : Point} {m n : Point → ℝ} {u v w : Data} {x : Pt}
variable (b : Frame c c.LStar) (h : ActionData c F P) (hg : g.Admissible)

def phase (g : Geometry) (c : Cells) (u : Data) (p : Point) :=
  pair (some tau) (wave u p) (tensor (g.φpath c p.1 p.2.1) sin) = 0

lemma phase_factor (g : Geometry) (c : Cells) (p : Point) :
    tensor (g.φpath c p.1 p.2.1) sin =
      (slope g (base p) ^ (1/6 : ℝ)) • stretchS (length g p) (tensor c.φ sin) := by
  funext z
  change (slope g (base p) ^ (1/6 : ℝ) * c.φ (length g p * z.1)) * sin z.2 =
    slope g (base p) ^ (1/6 : ℝ) * (c.φ (length g p * z.1) * sin z.2)
  rw [mul_assoc]

include hg

lemma phase_restore (hc : c.Lines) (hu : Family (unitBand g c) u)
    (hp : p ∈ band g c) (he : gauge c u (down g p)) : phase g c (restore g u) p := by
  have ha := (wave_core (unit_domain hg c).stable hu (down_mem hp)).smooth.continuous
  have hb : Continuous (tensor c.φ sin) :=
    ((hc.lower_mode.1.smooth hc.2.1).continuous.comp continuous_fst).mul
      (continuous_sin.comp continuous_snd)
  rw [phase,wave_restore,phase_factor,pair_smul,pair_smul_right,
    pair_scale ha hb (length_pos hp.1),show pair _ _ _ = 0 from he,mul_zero,mul_zero,mul_zero]

lemma variation_restore (hu : Family (unitBand g c) u) (hw : Family (unitBand g c) w)
    (m n : Point → ℝ) (hp : p ∈ band g c) :
    variation (speedUp g m p) (speedUp g n p) (restore g u) (restore g w) p =
      length g p ^ 4 * variation (m (down g p)) (n (down g p)) u w (down g p) := by
  rw [variation,variation,mean_angular hg hu hw hp,mean_angular hg hu hu hp,speedUp,speedUp]
  ring

lemma linear_restore (hu : Family (unitBand g c) u) (hw : Family (unitBand g c) w)
    (m n : Point → ℝ) (hp : p ∈ band g c) (s : ℝ) :
    linear (speedUp g m p) (speedUp g n p) (upper g c) (restore g u) (restore g w) p s =
      length g p ^ 4 * linear (m (down g p)) (n (down g p)) (stretchLine c.upper)
        u w (down g p) (length g p*s) := by
  rw [PhaseModel.linear,PhaseModel.linear,normal_two,angular_two hg hw hp,angular_two hg hu hp,speedUp,speedUp]
  simp only [upper,restore]
  ring

lemma phase_correct {m n : Point → ℝ} (hr : Result b (unitBand g c) v m w n)
    (hp : p ∈ band g c) (hz : p.2.2 = polar j 0) (hj : 0 ≤ j) :
    phase g c (restore g w) p := by
  apply phase_restore hg b.lines hr.family hp
  refine hr.phase _ (down_mem hp) (j/power g (base p)) ?_
    (div_nonneg hj (fourThirds_pos hp.1).le)
  change (amp g (base p))⁻¹ • p.2.2 = _
  rw [hz]
  exact polar_scale hp.1 hj _

end Tangential.PhaseScale
