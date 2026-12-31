module
public import Proofs.WaveLevel.Index

/-! Differentiating the weak Neumann equation on the actual corrected family. -/
@[expose] public noncomputable section
namespace Tangential.WaveLevel
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall WaveQuasi GapForm CylPath WaveTrial WaveParam WaveEquation

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {u v f : Field} {U : Wall.System g h u} {V : Wall.System g h v}
  {i j : ℕ} {X Y : graph g.Ω} {F D R : H g.Ω} {e γ ε α β C B K : ℝ}

open WaveEnergy WaveOps

def velocity (d : Built g c A I₀) (h I δ : ℝ) :=
  deriv (WaveEnergy.value d h I) δ

variable (z : Data d h I n)
include z

lemma poisson (δ : ℝ) [CompactSpace (↥(closure g.Ω))] :
    Poisson (velocity d h I δ)
      (includeC (Wall.domain d.geo) (deriv (WaveEnergy.load d h I) δ)) := by
  let L := (Wall.inverse g.Ω).comp (includeC (Wall.domain d.geo))
  have hx := ((load_reg z).differentiable (by simp) δ).hasDerivAt
  have hy := ((curve_reg z).differentiable (by simp) δ).hasDerivAt
  have hd : velocity d h I δ =
      L (deriv (WaveEnergy.load d h I) δ + deriv (curve d h I) δ) :=
    (L.hasFDerivAt.comp_hasDerivAt δ (hx.add hy)).deriv
  have he : Poisson (velocity d h I δ)
      (includeC (Wall.domain d.geo)
        (deriv (WaveEnergy.load d h I) δ + deriv (curve d h I) δ) -
        J g.Ω (velocity d h I δ)) := by
    rw [hd]; exact inverse_poisson _
  rw [map_add,velocity,WaveEnergy.velocity z,add_sub_cancel_right] at he
  exact he

lemma critical_zero (hc : (waves d).Critical g A h n I δ) (hp : 0 < AlongPhase d h I δ) :
    coefficient d h I δ = 0 := by
  rw [Waves.Critical,WaveEnergy.identity z,z.multiplier,WaveEquation.scalar] at hc
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hp.ne')).resolve_right
    (z.length_pos δ).ne'

lemma load_deriv [CompactSpace (↥(closure g.Ω))] (hz : coefficient d h I δ = 0) :
    deriv (WaveEnergy.load d h I) δ = (h^2)⁻¹ •
      (deriv (coefficient d h I) δ • pack g (psi d h I δ) -
        pack g (g.potential h (actual d h I δ)) * deriv (curve d h I) δ) := by
  have hb : ContDiff ℝ ∞ (coefficient d h I) := z.solved.1.snd
  have ht := packed_deriv (g:=g) (Y:=psi d h I) (phase_smooth z.toCircuit) δ
  have hw := ((curve_reg z).differentiable (by simp) δ).hasDerivAt
  have hv := ((hb.differentiable (by simp) δ).hasDerivAt.smul ht)
  have hx := (hw.const_mul (pack g (g.Bh A h))).const_smul (2:ℝ)
  have hd := ((hv.sub hx).add (hw.mul hw)).const_smul ((h^2)⁻¹)
  rw [hz,zero_smul] at hd
  have he : pack g (g.potential h (actual d h I δ)) =
      (2:ℝ) • (pack g (g.Bh A h) - curve d h I δ) := by
    obtain ⟨⟨U⟩,_⟩ := systems z δ
    exact ContinuousMap.ext fun x => by
      rw [pack_at U.smooth.continuousOn,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
        pack_at z.upper.continuousOn,curve,pack_at (z.corrected_reg δ).continuousOn,
        actual_potential d z.pos,smul_eq_mul]
  rw [he]
  refine hd.deriv.trans ?_
  ext x
  simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.zero_apply,ContinuousMap.mul_apply,smul_eq_mul]
  ring

lemma variation (U : Wall.System g h (actual d h I δ)) (hz : coefficient d h I δ = 0) :
    Law U (velocity d h I δ) (deriv (coefficient d h I) δ • direction d h I δ) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  let L := includeC (Wall.domain d.geo)
  have he (v : Space g.Ω) :
      L (pack g (g.potential h (actual d h I δ)) * v) = Wall.mult U.w (L v) := by
    apply Lp.ext
    refine (product _ _ _).trans (EventuallyEq.trans ?_ (U.coeff (inc_ae _ v)).symm)
    filter_upwards [ae_restrict_mem U.dom.opened.measurableSet] with p hp
    rw [Pi.mul_apply,extend_apply _ (subset_closure hp),pack_at U.smooth.continuousOn]
    rfl
  have hh := poisson z δ
  rw [load_deriv z hz,map_smul,map_sub,map_smul,he] at hh
  rw [law_iff,velocity,WaveEnergy.velocity z]
  exact hh

lemma phase_cont (δ : ℝ) : ContinuousOn (phaseDeriv (corrected d h I) δ) g.closed := by
  have he : phaseDeriv (corrected d h I) δ = √(2*I) • psi d h I δ +
      phaseJet (WaveParam.correction d h I) 1 δ := by
    rw [WaveResidual.jet_one]
    exact funext fun x => ((phase_derivative z.toCircuit δ x).add
      (point_has z.solved x δ)).deriv
  rw [he,derivative_correction z.solved]
  exact (continuousOn_const.smul
    (phase_test z.toCircuit δ).1.continuous.continuousOn).add (extend_cont _)

lemma energy_sign (hz : coefficient d h I δ = 0) (hp : 0 < AlongPhase d h I δ) :
    Real.sign (iteratedDeriv 2 ((waves d).energy g A h n I) δ) =
      Real.sign (deriv (coefficient d h I) δ) := by
  let : CompactSpace (↥(closure g.Ω)) := isCompact_iff_compactSpace.mp d.geo.compact
  have hd : ContDiff ℝ ∞ (direction d h I) :=
    (includeC (Wall.domain d.geo)).contDiff.comp (packed_smooth (g:=g) (phase_smooth z.toCircuit))
  have hv : ContDiff ℝ ∞ (tangent d h I) :=
    ((contDiff_const (c:=√(2*I))).smul hd).add ((massOf g.Ω).contDiff.comp
      (contDiff_infty_iff_deriv.mp z.solved.1).2)
  have ht := ((hd.inner ℝ hv).differentiable (by simp) δ).hasDerivAt
  have hb : ContDiff ℝ ∞ (coefficient d h I) := z.solved.1.snd
  have he := ((hb.differentiable (by simp) δ).hasDerivAt.mul ht).deriv
  rw [hz,zero_mul,add_zero] at he
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    show deriv ((waves d).energy g A h n I) = _ from funext (WaveEnergy.derivative z)]
  rw [z.factor] at hp
  exact (congrArg Real.sign he).trans (sign_mul_pos _
    (pos_of_mul_pos_right hp (inv_nonneg.mpr (z.length_pos δ).le)))

end Tangential.WaveLevel
