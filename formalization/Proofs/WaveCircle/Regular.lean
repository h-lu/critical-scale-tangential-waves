module
public import Proofs.WaveEnergy.Multiplier
public import Proofs.WaveJoint.Boundary

/-! The corrected family is jointly smooth up to the wall and has controlled second-order error jets. -/
@[expose] public noncomputable section
namespace Tangential.WaveCircle
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

open WaveEnergy

def freeTerm (d : Built g c A I₀) (h I t : ℝ) : Field :=
  fun p => (h^2)⁻¹ * coefficient d h I t * psi d h I t p
def linearTerm (g : Geometry) (A : ℝ → Field) (h : ℝ) : Field :=
  fun p => (-2)*(h^2)⁻¹ * g.Bh A h p

variable (z : Data d h I n)
include z

lemma source : Joint (freeTerm d h I) := by
  have hb : ContDiff ℝ ∞ (coefficient d h I) := z.solved.1.snd
  exact (contDiff_const.mul (hb.comp contDiff_fst)).mul (phase_smooth z.toCircuit)

lemma law (t : ℝ) :
    ⇑(includeC (Wall.domain d.geo) (WaveEnergy.load d h I t)) =ᵐ[μ g.Ω]
      poly (freeTerm d h I t) (linearTerm g A h) (constant h) (corrected d h I t) := by
  filter_upwards [inc_ae (Wall.domain d.geo) (WaveEnergy.load d h I t),
    ae_restrict_mem d.geo.isOpen.measurableSet] with p hp hm
  rw [hp,extend_apply _ (subset_closure hm)]
  simp only [WaveEnergy.load,curve,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,
    pack_at (phase_test z.toCircuit t).1.continuous.continuousOn,
    pack_at z.upper.continuousOn,pack_at (z.corrected_reg t).continuousOn,poly,
    Pi.add_apply,Pi.mul_apply,freeTerm,linearTerm,constant]
  ring

lemma joint :
    ContDiffOn ℝ ∞ (Function.uncurry (corrected d h I)) (univ ×ˢ g.closed) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  apply WaveJoint.boundary (Y₀:=freeTerm d h I) (u:=linearTerm g A h) (v:=constant h)
  exact ⟨d.geo,WaveEnergy.value d h I,
    fun t => includeC (Wall.domain d.geo) (WaveEnergy.load d h I t),
    value_reg z,(includeC (Wall.domain d.geo)).contDiff.comp (load_reg z),source z,
    contDiffOn_const.mul z.upper,contDiffOn_const,WaveEnergy.weak z,
    fun t => (value_rep z t).val,fun t => (z.corrected_reg t).continuousOn,law z⟩

lemma joint_error :
    ContDiffOn ℝ ∞ (Function.uncurry (WaveParam.correction d h I)) (univ ×ˢ g.closed) := by
  apply ((joint z).sub (WaveTrial.smooth z.toCircuit).contDiffOn).congr
  intro p _
  change WaveParam.correction d h I p.1 p.2 = (trial d h I p.1 p.2 + WaveParam.correction d h I p.1 p.2) - _
  exact (add_sub_cancel_left _ _).symm

lemma h2 {K : ℝ} (hk : ∀ e : H g.Ω, ∀ u : Field, ContDiffOn ℝ ∞ u g.Ω →
    ⇑(J g.Ω (Wall.inverse g.Ω e)) =ᵐ[μ g.Ω] u → H2size g.Ω u ≤ K*‖e‖)
    (hp : 0 < K) (i : ℕ) (t : ℝ) :
    H2size g.Ω (phaseJet ((waves d).error h n I) i t) ≤
      K*‖iteratedDeriv i (answer d h I) t‖ := by
  rw [error_eq]
  exact (hk (iteratedDeriv i (answer d h I) t).1 _
    (WaveJoint.interior_jet d.geo.isOpen (joint_error z) i t) (jet_ae z.solved i t)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _) hp.le)

end Tangential.WaveCircle
