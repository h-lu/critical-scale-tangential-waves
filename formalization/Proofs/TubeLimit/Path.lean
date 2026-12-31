module
public import Proofs.SmoothLimit.Compose

/-! The two tangential and normal chart scales at arbitrary converging centers. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry

variable {g : Geometry} {h a : Steps} {y : ℝ}

def width (g : Geometry) (h a : Steps) : Steps := fun n => h n / third (g.κ (a n))
def site (g : Geometry) (h a : Steps) (n : ℕ) (p : Pt) :=
  g.tube (a n + width g h a n*p.2) (width g h a n*p.1)
def path (g : Geometry) (h a : Steps) : Maps := fun n p => (h n)⁻¹ • site g h a n p

structure Center (g : Geometry) (h a : Steps) (y : ℝ) : Prop where
  geo : g.Admissible
  pos : ∀ n, 0 < h n
  small : Tendsto h atTop (𝓝[>] 0)
  center : Tendsto a atTop (𝓝 y)

namespace Center
variable (s : Center g h a y)
include s

lemma zero : Tendsto h atTop (𝓝 0) := s.small.mono_right nhdsWithin_le_nhds
lemma scale : Tendsto (fun n => third (g.κ (a n))) atTop (𝓝 (third (g.κ y))) :=
  (s.geo.third_cont.tendsto y).comp s.center
lemma strength : Tendsto (fun n => twoThirds (g.κ (a n))) atTop (𝓝 (twoThirds (g.κ y))) :=
  ((s.geo.smooth_pow _).continuous.tendsto y).comp s.center
lemma narrow : Tendsto (width g h a) atTop (𝓝 0) := by
  simpa only [zero_div] using! s.zero.div s.scale (third_pos (s.geo.pos y)).ne'
lemma ratio : Tendsto (fun n => (h n)⁻¹ * width g h a n) atTop (𝓝 ((third (g.κ y))⁻¹)) := by
  simpa only [width,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (s.pos _).ne',one_mul]
    using! (show Tendsto (fun n => (third (g.κ (a n)))⁻¹) _ _ from
      s.scale.inv₀ (third_pos (s.geo.pos y)).ne')
lemma smooth (n : ℕ) : ContDiff ℝ ∞ (site g h a n) :=
  s.geo.frame.tube_smooth.comp ((chart_control s.center s.narrow).moving.smooth n)

lemma velocities {f : Field} (hf : ContDiff ℝ ∞ f) :
    let Y := fun n => (h n)⁻¹ • (f ∘ chart a (width g h a) n)
    Bounded (fun n => dx (Y n)) ∧ Bounded (fun n => dy (Y n)) := by
  have hu := chart_control s.center s.narrow
  simp only [dx_smul,dy_smul,chart_x (hf.differentiable (by simp)),
    chart_y (hf.differentiable (by simp)),smul_smul]
  exact ⟨(hu.fixed_comp (dy_smooth hf)).scale s.ratio,(hu.fixed_comp (dx_smooth hf)).scale s.ratio⟩

lemma moving : Moving (path g h a) := by
  have hu := s.geo.frame.tube_smooth
  exact ⟨fun n => (s.smooth n).const_smul _,(s.velocities hu.fst).1,(s.velocities hu.fst).2,
    (s.velocities hu.snd).1,(s.velocities hu.snd).2⟩

lemma original (n : ℕ) (p : Pt) : h n • path g h a n p = site g h a n p :=
  smul_inv_smul₀ (s.pos n).ne' _

end Center

end Tangential.TubeLimit

