module
public import Proofs.PhaseUpper.Leading
public import Proofs.PhaseSum.Bounds
public import Proofs.ReflectLift.Descend

/-! Common radii and the concrete approximation in the original phase coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

def normal (x : WPoint) := x.2.2.1

structure Built (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) where
  coeff : Formal g c A
  F : ℝ → Field
  P : Line
  ξ : Line
  χ : Line
  ζ : Line
  ε : ℕ → ℝ
  geo : g.Admissible
  act : ActionData c F P
  upper : g.Upper c A
  range : I₀ ∈ Ioo 0 (g.Imax c)
  outer : Cutoff ξ 1 2
  inner : Cutoff χ (1/3) (1/2)
  speed : Ready (kRange I₀) 0 coeff.K ζ ε
  profile : Ready (wRange I₀) normal coeff.W ζ ε

theorem build (h : ActionData c F P) (hg : g.Admissible) (ha : g.Upper c A)
    (hi : I₀ ∈ Ioo 0 (g.Imax c)) : Nonempty (Built g c A I₀) := by
  obtain ⟨d⟩ := formal h hg ha
  obtain ⟨ξ,hξ⟩ := PhaseSeries.cutoff (by norm_num : (1:ℝ) < 2)
  obtain ⟨χ,hχ⟩ := PhaseSeries.cutoff (by norm_num : (1/3:ℝ) < 1/2)
  obtain ⟨ζ,hζ⟩ := PhaseSeries.cutoff (by norm_num : (1/2:ℝ) < 1)
  have hk : Coefficients (kRange I₀) 0 d.K := by
    have hh := fun i q hq => (d.rep i).reg h hg hi.2 (q:=q) hq
    refine ⟨hh,fun i k a _ => ?_⟩
    simpa using boundK hg (d.rep i).periodic (hh i) k
  have hw : Coefficients (wRange I₀) normal d.W :=
    ⟨fun i _ hx => (d.regular h hg i).smooth h hg hi.2 hx,
      fun i m _ ha => (d.regular h hg i).bound h hg hi.2 ha m⟩
  obtain ⟨ε,he,hb⟩ := radii hζ (fun i =>
    (PhaseSum.possible hζ hk i).and (PhaseSum.possible hζ hw i))
  exact ⟨⟨d,F,P,ξ,χ,ζ,ε,hg,h,ha,hi,hξ,hχ,⟨hk,he,fun i => (hb i).1⟩,
    ⟨hw,he,fun i => (hb i).2⟩⟩⟩

namespace Built
variable (d : Built g c A I₀)

def K (t : ℝ) := series d.ζ d.ε d.coeff.K 0 t
def W (t : ℝ) := series d.ζ d.ε d.coeff.W 0 t
def sheet (t : ℝ) : Field := fun z => d.χ (√t*z.2) * d.W t (1,z.1,z.2,0)
def approx : Approximation :=
  ⟨d.ξ,d.χ,d.K,d.W,fun t => ReflectLift.extend g t (d.sheet t)⟩

end Built

end Tangential.PhaseBuild
