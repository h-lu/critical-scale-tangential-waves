module
public import Proofs.ModeAxis.Bundle

/-! The limiting finite-rank term in normalized coordinates. -/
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

def source (R B D f : Field) : Field := fun p =>
  ModeIntegral.slope R f p.2 * B p + Deformation.proj R f p.2 * D p +
    (-ModeIntegral.slope B f p.2 -
      (2*Deformation.proj R D p.2 * Deformation.proj R f p.2 - Deformation.proj D f p.2)) * R p

def term (V R f : Field) : Field :=
  source R ((-2:ℝ) • dy R) (MovingTest.op V R) f

def sources (g : Geometry) (ρ : ℝ) (H Y : Steps) (W R₀ F : Solutions) : Solutions :=
  fun n => forcing g ρ (H n) (Y n) (axes ρ H Y R₀ n) (speeds g ρ H Y R₀ n)
    (actions g ρ H Y W R₀ n) (F n)

lemma Tests.forcing (e : Tests g ρ H Y W R₀ V R) (d : TubeLimit.Center g H Y y)
    (hρ : 0 < ρ) (hb : ∀ n, Setup g (H n) (R₀ n)) (hf : Ambient ρ H F f) :
    Follows (sources g ρ H Y W R₀ F) (term V R f) := by
  have w := e.weighted d hρ hb
  intro p X hx
  have hq := w.axis.read hf.toBackground hx.snd_nhds
  have hq' := w.axis.derivative hf hρ hx.snd_nhds
  have hv := w.velocity.derivative hf hρ hx.snd_nhds
  have h₁ := w.axis.read e.action.bg hx.snd_nhds
  have h₂ := w.action.read hf.toBackground hx.snd_nhds
  have h₃ := ((h₁.const_mul 2).mul hq).sub h₂
  exact ((hq'.mul (e.velocity.limit p X hx)).add (hq.mul (e.action.limit p X hx))).add
    ((hv.neg.sub h₃).mul (e.axis.limit p X hx))

lemma Tests.continuous (e : Tests g ρ H Y W R₀ V R) (hH : Tendsto H atTop (𝓝[>] 0))
    (hf : Ambient ρ H F f) : Continuous (term V R f) := by
  have hs {G : Solutions} {r : Field} (hr : Edge ρ H G r) : Continuous (ModeIntegral.slope r f) :=
    (hr.continuous hH hf.tangent).add (hr.tangent.continuous hH hf.toBackground)
  have hq := e.axis.continuous hH hf.toBackground
  have h₁ := e.axis.continuous hH e.action.bg
  have h₂ := e.action.continuous hH hf.toBackground
  have hm := (((continuous_const (y:=(2:ℝ))).mul h₁).mul hq).sub h₂
  exact ((((hs e.axis).comp continuous_snd).mul e.velocity.cont).add
    ((hq.comp continuous_snd).mul e.action.cont)).add
    ((((hs e.velocity).neg.sub hm).comp continuous_snd).mul e.axis.cont)

end Tangential.ModeAxis
