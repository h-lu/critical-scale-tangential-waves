module
public import Waves.Oscillation
public import Waves.Selection
public import Waves.CurveSpectrum

/-! # Shared witness requirements for the principal statements
No assumption on the existence or classification of matched cells enters
the public theorems. The construction is required on every admissible curve.
-/

@[expose] public noncomputable section
namespace Tangential
open Set

def UpperTheory (g : Geometry) (c : Cells) (A : ℝ → Field) :=
  g.Upper c A ∧ g.Localization c A ∧ g.Automatic c A

def Constructed (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) (b : Waves) :=
  b.p.Realization g c A I₀ ∧ b.Curve g c A I₀ ∧ b.FixedBand g c A I₀

def RecoveredFamily (g : Geometry) (c : Cells) (A : ℝ → Field) (I₀ : ℝ) (b : Waves) :=
  Constructed g c A I₀ b ∧ b.p.SectionIdentity g I₀ ∧
  b.p.Capture g A I₀ ∧ b.Converse g A I₀

def DomainTheory (g : Geometry) (c : Cells) (A : ℝ → Field) (b : ℝ → Waves) :=
  UpperTheory g c A ∧ g.Endpoint c ∧ g.FrozenKernel c ∧
  (∀ I₀ ∈ Ioo 0 (g.Imax c),
    RecoveredFamily g c A I₀ (b I₀) ∧ g.FirstShift c (b I₀).p ∧
    ∀ P : ℝ, 0 < P → (b I₀).p.CylinderGap g c A I₀ P ∧ (b I₀).TransferGap g A I₀ P) ∧
  g.Selection c A b ∧ g.Oscillation c A ∧ g.RefinedSpacing c A

end Tangential
