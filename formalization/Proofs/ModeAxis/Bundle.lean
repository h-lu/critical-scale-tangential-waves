module
public import Proofs.ModeAxis.Tests

/-! Simultaneous projection tests in normalized coordinates for any given family of physical sections. -/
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

structure Tests (g : Geometry) (ρ : ℝ) (H Y : Steps) (W R₀ : Solutions) (V R : Field) : Prop where
  axis : Edge ρ H (axes ρ H Y R₀) R
  velocity : Edge ρ H (speeds g ρ H Y R₀) ((-2:ℝ) • dy R)
  action : Test ρ H (actions g ρ H Y W R₀) (MovingTest.op V R)
  potential : Follows (potentials g ρ H Y W) V

theorem tests (d : TubeLimit.Center g H Y y) (hρ : 0 < ρ)
    (hh : ∀ n, SmallStep g (H n)) (hb : ∀ n, Setup g (H n) (R₀ n))
    (hR : g.Sections cell A H U R₀) (hK : 0 < K)
    (hw : ∀ n, ModeDecay.Walls g (H n) (W n) a K) (hs : ∀ n, ContDiffOn ℝ ∞ (W n) g.Ω)
    (hr : LocalSmooth (fun n => slide (H n) (Y n) (R₀ n))
      (fun x => √ρ * R (ρ*x.1,ρ*x.2)))
    (hV : Follows (potentials g ρ H Y W) V) (hv : Continuous V) : Tests g ρ H Y W R₀ V R := by
  have hj := section_jets hb hR
  have ht (n : ℕ) := TubeLap.base (hb n)
  have hd (n : ℕ) := (ht n).action (hb n) (hs n)
  have hp := points_axis hρ hr
  have ha : Jets (axes ρ H Y R₀) := scaled d.pos hρ Y hj _
  have h₁ := edge ha (fun n => cut_pull (ht n) ρ (Y n) _) hp
  have hk := ModeBounds.velocity d.geo hh ht hj
  have hβ : Jets (speeds g ρ H Y R₀) := scaled d.pos hρ Y hk _
  have h₂ := edge hβ (fun n => cut_pull ((ht n).velocity (hb n)) ρ (Y n) _) (speed_limit d hb h₁)
  have h₃ : Fall (actions g ρ H Y W R₀) := by
    unfold actions ModeScale.action
    rw [rewrite_pull d.pos]
    exact fall (ModeBounds.action d.geo hh hb ht hj hw hK) hρ _ _
  have h₄ := action_limit d (fun n => (ht n).smooth) ha hp hV
  have hf := (bounded ha).limit hp
  refine ⟨h₁,h₂,⟨fun n => ?_,fun n => cut_pull (hd n) _ _ _,h₃,h₄,?_⟩,hV⟩
  · exact (smooth_pull (hd n).smooth ρ (H n) (Y n)).const_smul (ρ^2*√ρ)⁻¹
  exact (hv.mul hf.1.continuous).sub (cont_lap (c2 hf.1))

structure WeightedTests (g : Geometry) (ρ : ℝ) (H Y : Steps) (W R₀ : Solutions) (V R : Field) : Prop where
  axis : Edge ρ H (weighted g ρ H Y (axes ρ H Y R₀)) R
  velocity : Edge ρ H (weighted g ρ H Y (speeds g ρ H Y R₀)) ((-2:ℝ) • dy R)
  action : Test ρ H (weighted g ρ H Y (actions g ρ H Y W R₀)) (MovingTest.op V R)

lemma Tests.weighted (e : Tests g ρ H Y W R₀ V R) (d : TubeLimit.Center g H Y y)
    (hρ : 0 < ρ) (hb : ∀ n, Setup g (H n) (R₀ n)) :
    WeightedTests g ρ H Y W R₀ V R :=
  ⟨e.axis.weight d hρ hb,e.velocity.weight d hρ hb,e.action.weight d hb⟩

end Tangential.ModeAxis
