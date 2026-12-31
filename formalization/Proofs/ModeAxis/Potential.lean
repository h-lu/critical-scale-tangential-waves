module
public import Proofs.ModeAxis.Forcing

/-! Identification of the limiting potential with the one used by the frozen deformation. -/
@[expose] public noncomputable section
namespace Tangential.ModeAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModeChart ModeWindow ModeCompact ModeScale ModeIntegral
open Wall.Blowup Rates SmoothLimit
open _root_.Tangential.Geometry

variable {g : Geometry} {h a ρ t s y S η : ℝ} {p x : Pt} {f r R V : Field}
  {H Y Z T : Steps} {U W F G : Solutions} {X : ℕ → Pt} {cell : Cells}
variable {k : ℝ} {B K : ℝ} {A : ℝ → Field} {m : ℕ}

variable {R₀ : Solutions}

lemma positive (hg : g.Admissible) (hc : cell.Lines) (y : ℝ) : 0 < g.b cell y :=
  mul_pos (sqrt_pos.mpr hc.v₀_pos) (third_pos (hg.pos _))

lemma offset_value (hg : g.Admissible) (A : ℝ → Field) (h y : ℝ) (u : Field) (x : Pt) :
    deficit A h u (chart g h (ModeChart.pair h y x)) =
      twoThirds (g.κ y) * g.Scaled A h u y (third (g.κ y) • x) := by
  have ht := (third_pos (hg.pos y)).ne'
  rw [Scaled,mul_div_cancel₀ _ (twoThirds_pos (hg.pos y)).ne']
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,show ∀ s, h / third (g.κ y) * (third (g.κ y) * s) = h*s by intro s; field_simp,
    TubeMeasure.chart,ModeChart.pair]

lemma deficit_limit (d : TubeLimit.Center g H Y y)
    (hf : LocalSmooth (TubeLimit.seen g A H Y U) f) (ρ : ℝ)
    (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => deficit A (H n) (U n) (chart g (H n) (slot ρ (H n) (Y n) (X n))))
      atTop (𝓝 (twoThirds (g.κ y) * f (third (g.κ y) • contract ρ x))) := by
  have he := d.strength.mul (SmoothLimit.follows hf _ _ (d.scale.smul (contract_limit ρ hx)))
  exact he.congr fun n => (offset_value d.geo A (H n) (Y n) (U n) (contract ρ (X n))).symm

def fields (g : Geometry) (H : Steps) (U : Solutions) (T : Steps) : Solutions :=
  fun n => TubeWeak.pot g (H n) (U n) (T n)

lemma value (hg : g.Admissible) (hc : cell.Lines) (f : Field) (y : ℝ) (x : Pt) :
    ((g.b cell y)^2)⁻¹ * (2*(g.B₀ cell.upper y ((g.b cell y)⁻¹*x.1) -
      twoThirds (g.κ y) * f (third (g.κ y) • contract (g.b cell y) x)) - 0) =
        Deformation.potential cell f x := by
  have hp := sqrt_pos.mpr hc.v₀_pos
  have ht := third_pos (hg.pos y)
  have hi (s : ℝ) : third (g.κ y)*((g.b cell y)⁻¹*s) = s/√cell.v₀ := by
    rw [Geometry.b]; field_simp
  rw [B₀,hi,show third (g.κ y) • contract (g.b cell y) x = (x.1/√cell.v₀,x.2/√cell.v₀)
    from Prod.ext (hi _) (hi _),Geometry.b,mul_pow,sq_sqrt hc.v₀_pos.le,third_sq (hg.pos y),
    Deformation.potential,Cells.V,Cells.normalized]
  have hv := hc.v₀_pos
  have hz := twoThirds_pos (hg.pos y)
  field_simp
  ring

theorem limit (d : TubeLimit.Center g H Y y) (hc : cell.Lines)
    (hu : g.Upper cell A) (ht : Tendsto T atTop (𝓝 0))
    (hf : LocalSmooth (TubeLimit.seen g A H Y U) f) :
    Follows (potentials g (g.b cell y) H Y (fields g H U T)) (Deformation.potential cell f) := by
  intro x X hx
  let ρ := g.b cell y
  have h₁ := TubeLimit.expansion d.pos d.small hu.2.2 (line_limit d ρ hx.snd_nhds)
    (hx.fst_nhds.const_mul ρ⁻¹)
  have h₂ := deficit_limit d hf ρ hx
  have he := (((h₁.sub h₂).const_mul 2).sub ht).const_mul ((ρ^2)⁻¹)
  rw [← value d.geo hc f y x]
  refine he.congr fun n => ?_
  change _ = (ρ^2)⁻¹ * (2*(U n (chart g (H n) (slot ρ (H n) (Y n) (X n))) -
    g.p (chart g (H n) (slot ρ (H n) (Y n) (X n))))/H n - T n)
  rw [Bh,deficit,← sub_div]
  simp only [TubeMeasure.chart,slot,atLine,ModeChart.pair,contract]
  ring

end Tangential.ModeAxis
