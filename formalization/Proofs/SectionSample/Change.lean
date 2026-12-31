module
public import Proofs.SectionSample.Across

/-! Exact re-centering in units determined by the local slope of the crossing. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

open TubeLimit
variable {g : Geometry} {A : ℝ → Field} {u : Field} {h : ℝ}

def scale (g : Geometry) (y : ℝ) := third (g.κ y)
def offset (g : Geometry) (a b d : ℝ) (p : Pt) : Pt :=
  let ρ := scale g a / scale g b
  (ρ*p.1,ρ*p.2+scale g a*d)

lemma scaled_periodic (hg : g.Admissible) :
    Function.Periodic (g.Scaled A h u) g.ell := by
  intro y
  funext p
  simp only [Geometry.Scaled,hg.k_period y]
  rw [add_right_comm]
  exact congrArg (fun x => Geometry.deficit A h u x / twoThirds (g.κ y))
    (hg.frame.tube_period _ _)

lemma recenter (hg : g.Admissible) (a d : ℝ) (p : Pt) :
    let b := a+h*d
    g.Scaled A h u b p =
      g.Scaled A h u a (offset g a b d p) * (twoThirds (g.κ a)/twoThirds (g.κ b)) := by
  intro b
  have ha := third_pos (hg.pos a)
  have hb := third_pos (hg.pos b)
  have ht := twoThirds_pos (hg.pos a)
  have h₁ : h/scale g a * (offset g a b d p).1 = h/scale g b * p.1 := by
    simp only [offset,scale]
    field_simp
  have h₂ : a+h/scale g a * (offset g a b d p).2 = b+h/scale g b*p.2 := by
    have he : b = a+h*d := rfl
    simp only [offset,scale]
    field_simp
    rw [he]; ring
  simp only [scale] at h₁ h₂
  simp only [Geometry.Scaled,h₁,h₂,← mul_div_assoc,div_mul_cancel₀ _ ht.ne']

lemma scale_pos (hg : g.Admissible) (y : ℝ) : 0 < scale g y := third_pos (hg.pos _)

lemma scale_period (hg : g.Admissible) : Function.Periodic (scale g) g.ell :=
  hg.k_period.comp third

end Tangential.SectionSample
