module
public import Proofs.WaveEquation.Tangent

/-! The corrected circle as a smooth curve of continuous functions and of Neumann form vectors. -/
@[expose] public noncomputable section
namespace Tangential.WaveEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

def curve (d : Built g c A I₀) (h I δ : ℝ) := pack g (corrected d h I δ)
def load (d : Built g c A I₀) (h I δ : ℝ) : Space g.Ω :=
  (h^2)⁻¹ • (coefficient d h I δ • pack g (psi d h I δ) -
    (2:ℝ) • (pack g (g.Bh A h) * curve d h I δ) + curve d h I δ * curve d h I δ)
def value (d : Built g c A I₀) (h I δ : ℝ) : graph g.Ω :=
  Wall.inverse g.Ω (includeC (Wall.domain d.geo) (load d h I δ + curve d h I δ))

variable (z : Data d h I n)
include z

lemma curve_eq (δ : ℝ) : curve d h I δ =
    pack g (trial d h I δ) + readC (Wall.domain d.geo) (answer d h I δ) := by
  apply ContinuousMap.ext
  intro x
  rw [curve,pack_at (z.corrected_reg δ).continuousOn,ContinuousMap.add_apply,
    pack_at (WaveTrial.test z.toCircuit δ).1.continuous.continuousOn,
    corrected,Pi.add_apply,WaveParam.correction,extend_apply _ x.2]

lemma curve_reg [CompactSpace (↥(closure g.Ω))] :
    ContDiff ℝ ∞ (curve d h I) := by
  rw [show curve d h I = _ from funext (curve_eq z)]
  exact (packed_smooth (Y:=trial d h I) (WaveTrial.smooth z.toCircuit)).add
    ((readC (Wall.domain d.geo)).contDiff.comp z.solved.1)

lemma load_reg [CompactSpace (↥(closure g.Ω))] :
    ContDiff ℝ ∞ (load d h I) := by
  have hb : ContDiff ℝ ∞ (coefficient d h I) := z.solved.1.snd
  have ht := packed_smooth (g:=g) (Y:=psi d h I) (phase_smooth z.toCircuit)
  exact (contDiff_const (c:=(h^2)⁻¹)).smul (((hb.smul ht).sub
    ((contDiff_const (c:=(2:ℝ))).smul ((contDiff_const (c:=pack g (g.Bh A h))).mul (curve_reg z)))).add ((curve_reg z).mul (curve_reg z)))

lemma value_reg : ContDiff ℝ ∞ (value d h I) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  exact (Wall.inverse _).contDiff.comp ((includeC (Wall.domain d.geo)).contDiff.comp ((load_reg z).add (curve_reg z)))

lemma load_at (δ : ℝ) (hx : x ∈ g.Ω) :
    -lap (corrected d h I δ) x = Wall.extend (load d h I δ) x := by
  have ht := z.residual δ hx
  rw [Geometry.residual,Pi.smul_apply,smul_eq_mul] at ht
  rw [extend_apply _ (subset_closure hx)]
  simp only [load,curve,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,smul_eq_mul,pack_at (phase_test z.toCircuit δ).1.continuous.continuousOn,
    pack_at z.upper.continuousOn,pack_at (z.corrected_reg δ).continuousOn]
  have hh := z.pos
  field_simp
  linear_combination ht

lemma value_rep (δ : ℝ) : Rep (value d h I δ) (jet (corrected d h I δ)) := by
  refine (Wall.domain d.geo).classical_inverse (classical_of_smooth (z.corrected_reg δ))
    (z.neumann δ) (extend_cont _) ?_ (inc_ae _ _)
  intro x hx
  rw [load_at z δ hx,extend_apply _ (subset_closure hx),extend_apply _ (subset_closure hx),
    ContinuousMap.add_apply,curve,pack_at (z.corrected_reg δ).continuousOn]

lemma mass_eq (δ : ℝ) :
    J g.Ω (value d h I δ) = includeC (Wall.domain d.geo) (curve d h I δ) := by
  rw [curve,pack_eq (z.corrected_reg δ).continuousOn]
  exact Lp.ext ((value_rep z δ).val.trans ((Wall.domain d.geo).ae_restrict _).symm)

lemma weak (δ : ℝ) : Poisson (value d h I δ) (includeC (Wall.domain d.geo) (load d h I δ)) := by
  have he : Poisson (value d h I δ)
      (includeC (Wall.domain d.geo) (load d h I δ + curve d h I δ) -
        J g.Ω (value d h I δ)) := inverse_poisson _
  rw [map_add,mass_eq z δ,add_sub_cancel_right] at he
  exact he

end Tangential.WaveEnergy
