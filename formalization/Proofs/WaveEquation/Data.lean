module
public import Proofs.WaveParam.Answer

/-! Physical coefficients of the solved equation and exact orthogonality in mass. -/
@[expose] public noncomputable section
namespace Tangential.WaveEquation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

structure Data (d : Built g c A I₀) (h I : ℝ) (n : ℕ) : Prop extends Circuit d h 1 I n where
  posI : 0 < I
  upper : ContDiffOn ℝ ∞ (g.Bh A h) g.closed
  solved : Solved d h I
  mass : ∀ δ, 0 < sqMass g.Ω (psi d h I δ)

lemma data (d : Built g c A I₀) (hP : 0 < P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ I n, Circuit d h 1 I n → h^P ≤ I → Data d h I n := by
  filter_upwards [upper_reg d,(WaveParam.result d hP).2,WaveQuasi.relative d hP one_pos]
    with h hu hs hm I n z hi
  exact ⟨z,(Real.rpow_pos_of_pos z.pos P).trans_le hi,hu,hs I n z hi,
    fun δ => (hm _ _ z hi δ).1⟩

def graphValue (d : Built g c A I₀) (h I δ : ℝ) := graphOf g.Ω (answer d h I δ)
def forcing (d : Built g c A I₀) (h I δ : ℝ) : H g.Ω :=
  (answer d h I δ).1 - massOf g.Ω (answer d h I δ)
def free (d : Built g c A I₀) (h I δ : ℝ) : Field := fun x =>
  (coefficient d h I δ*psi d h I δ x - defect d h I δ x)/h^2
def slope (d : Built g c A I₀) (h I δ : ℝ) : Field := fun x =>
  -potential d h I δ x/h^2
def constant (h : ℝ) : Field := fun _ => (h^2)⁻¹

lemma continuous (d : Built g c A I₀) (h I δ : ℝ) :
    ContinuousOn (WaveParam.correction d h I δ) g.closed := extend_cont _

lemma represents (d : Built g c A I₀) (h I δ : ℝ) :
    ⇑(J g.Ω (graphValue d h I δ)) =ᵐ[Wall.μ g.Ω] WaveParam.correction d h I δ :=
  read_ae (Wall.domain d.geo) _

lemma poisson (d : Built g c A I₀) (h I δ : ℝ) :
    Poisson (graphValue d h I δ) (forcing d h I δ) := inverse_poisson _

namespace Data
variable (z : Data d h I n)
include z

lemma potential_reg (δ : ℝ) : ContDiffOn ℝ ∞ (potential d h I δ) g.closed := by
  rw [show potential d h I δ = fun x => 2*(g.Bh A h x - trial d h I δ x) from
    funext (physical_eq d z.pos I δ)]
  exact contDiffOn_const.mul (z.upper.sub (WaveTrial.test z.toCircuit δ).1.contDiffOn)

lemma free_reg (δ : ℝ) : ContDiffOn ℝ ∞ (free d h I δ) g.closed :=
  ((contDiffOn_const.mul (phase_test z.toCircuit δ).1.contDiffOn).sub
    (defect_reg z.toCircuit z.upper δ)).div_const _

lemma slope_reg (δ : ℝ) : ContDiffOn ℝ ∞ (slope d h I δ) g.closed :=
  (z.potential_reg δ).neg.div_const _

lemma ortho (δ : ℝ) :
    (∫ x in g.Ω, WaveParam.correction d h I δ x * psi d h I δ x) = 0 := by
  have hh := congrArg Prod.snd (z.solved.2 δ)
  change ⟪direction d h I δ,J g.Ω (graphValue d h I δ)⟫ = -0 + 0 at hh
  rw [← inner_eq (represents d h I δ) (direction_ae z.toCircuit δ),real_inner_comm,hh]
  ring

lemma first (δ : ℝ) :
    let a := Wall.domain d.geo
    let v := readC a (answer d h I δ)
    h^2 • forcing d h I δ = includeC a
      (coefficient d h I δ • pack g (psi d h I δ) - pack g (defect d h I δ)
        - pack g (potential d h I δ) * v + v*v) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have hh := congrArg Prod.fst (z.solved.2 δ)
  dsimp only
  let a := Wall.domain d.geo
  let v := readC a (answer d h I δ)
  change h^2 • forcing d h I δ + includeC a (pack g (potential d h I δ) * v) -
    coefficient d h I δ • includeC a (pack g (psi d h I δ)) =
    -includeC a (pack g (defect d h I δ)) + includeC a (v*v) at hh
  rw [map_add,map_sub,map_sub,map_smul]
  rw [sub_eq_iff_eq_add.mp hh |> eq_sub_of_add_eq]
  abel

end Data

end Tangential.WaveEquation
