module
public import Proofs.PairEnds.Detect

/-! The difference of two physical deficits and the midpoint of their linear potentials. -/
@[expose] public noncomputable section
namespace Tangential.PairLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight ForcedLimit

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}

variable {D₀ : Field} {d C : ℝ}

def midpot (g : Geometry) (h : ℝ) (u v : Field) : Field :=
  fun p => (g.potential h u p + g.potential h v p)/2

def means (g : Geometry) (H : Steps) (U G : Solutions) : Solutions :=
  fun n => midpot g (H n) (U n) (G n)

def diffs (A : ℝ → Field) (H : Steps) (U G : Solutions) : Solutions :=
  fun n => Geometry.deficit A (H n) (U n) - Geometry.deficit A (H n) (G n)

lemma same (d : TubeLimit.Center g H Y y) (hc : c.Lines) (hu : g.Upper c A)
    (h₁ : LocalSmooth (TubeLimit.seen g A H Y U) W)
    (h₂ : LocalSmooth (TubeLimit.seen g A H Y G) W) :
    Follows (potentials g (g.b c y) H Y (means g H U G)) (Deformation.potential c W) := by
  intro x X hx
  have h := ModeAxis.limit d hc hu tendsto_const_nhds h₁ x X hx
  have k := ModeAxis.limit d hc hu tendsto_const_nhds h₂ x X hx
  have he := (h.add k).div_const 2
  rw [add_self_div_two] at he
  refine he.congr fun n => ?_
  let p := chart g (H n) (slot (g.b c y) (H n) (Y n) (X n))
  let r := ((g.b c y)^2)⁻¹
  change (r*(g.potential (H n) (U n) p - 0) + r*(g.potential (H n) (G n) p - 0))/2 =
    r*((g.potential (H n) (U n) p + g.potential (H n) (G n) p)/2)
  ring

lemma units (hg : g.Admissible) (hc : c.Lines) (W : Field) (y : ℝ) (p : Pt) :
    twoThirds (g.κ y) * W (third (g.κ y) • contract (g.b c y) p) =
      (g.b c y)^2 * c.normalized W p := by
  have hr := sqrt_pos.mpr hc.v₀_pos
  have ht := third_pos (hg.pos y)
  have hi (s : ℝ) : third (g.κ y)*((g.b c y)⁻¹*s) = s/√c.v₀ := by
    rw [Geometry.b]; field_simp
  rw [show third (g.κ y) • contract (g.b c y) p = (p.1/√c.v₀,p.2/√c.v₀)
    from Prod.ext (hi _) (hi _),Geometry.b,mul_pow,sq_sqrt hc.v₀_pos.le,third_sq (hg.pos y),
    Cells.normalized,mul_comm c.v₀,mul_assoc,mul_div_cancel₀ _ hc.v₀_pos.ne']

end Tangential.PairLimit
