module
public import Proofs.WaveEquation.Data

/-! Classical Neumann boundary condition and the exact projected nonlinear residual. -/
@[expose] public noncomputable section
namespace Tangential.WaveEquation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Wall CylPath WaveTrial WaveResidual WaveOps WaveParam

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace

variable {f u v : Field} {Y Z₁ : ℝ → Field} {i j : ℕ} {e C B K : ℝ}

namespace Data
variable (z : Data d h I n)
include z

lemma forcing_eq (δ : ℝ) :
    ⇑(forcing d h I δ) =ᵐ[Wall.μ g.Ω]
      poly (free d h I δ) (slope d h I δ) (constant h) (WaveParam.correction d h I δ) := by
  let D := Wall.domain d.geo
  let v := readC D (answer d h I δ)
  let F := coefficient d h I δ • pack g (psi d h I δ) - pack g (defect d h I δ)
        - pack g (potential d h I δ) * v + v*v
  have he : h^2 • forcing d h I δ = includeC D F := z.first δ
  have ht := inc_ae D F
  rw [← he] at ht
  have hu := (Lp.coeFn_smul ..).symm.trans ht
  filter_upwards [hu,ae_restrict_mem d.geo.isOpen.measurableSet] with p hp hh
  have hc : p ∈ closure g.Ω := subset_closure hh
  dsimp only [F] at hp
  rw [Pi.smul_apply,smul_eq_mul,extend_apply _ hc,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.mul_apply,
    smul_eq_mul,pack_at (phase_test z.toCircuit δ).1.continuous.continuousOn,
    pack_at (defect_reg z.toCircuit z.upper δ).continuousOn,
    pack_at (z.potential_reg δ).continuousOn] at hp
  have ha := z.pos
  simp only [poly,free,slope,constant,Pi.add_apply,Pi.mul_apply,WaveParam.correction,extend_apply _ hc]
  change h^2 * forcing d h I δ p = _ at hp
  field_simp
  linear_combination hp

lemma smooth (δ : ℝ) :
    ContDiffOn ℝ ∞ (WaveParam.correction d h I δ) g.closed ∧ Neumann g.Ω (WaveParam.correction d h I δ) ∧
    ∀ p ∈ g.Ω, -lap (WaveParam.correction d h I δ) p =
      poly (free d h I δ) (slope d h I δ) (constant h) (WaveParam.correction d h I δ) p := by
  have hi := WaveEquation.represents d h I δ
  have hx := Wall.represents (graphValue d h I δ)
  have hw := (poisson_iff hx EventuallyEq.rfl).mp (poisson d h I δ)
  have hl : Polynomial g.Ω (rep (graphValue d h I δ)) (forcing d h I δ)
      (free d h I δ) (slope d h I δ) (constant h) :=
    ⟨z.free_reg δ,z.slope_reg δ,contDiffOn_const,(z.forcing_eq δ).trans (poly_congr _ _ _ hi.symm)⟩
  have hc := WaveEquation.continuous d h I δ
  obtain ⟨hs,hn⟩ := (Wall.domain d.geo).smooth_neumann hx.form (Lp.memLp _) hw hl hc hi
  exact ⟨hs,hn,Wall.interior d.geo.isOpen hx.form.1 hw (hs.mono subset_closure) hi
    ((poly_cont hl.free.continuousOn hl.linear.continuousOn hl.quadratic.continuousOn hc).mono
      subset_closure) (z.forcing_eq δ)⟩

lemma correct_rep (δ : ℝ) :
    Rep (graphValue d h I δ) (jet (WaveParam.correction d h I δ)) :=
  rep_jet d.geo.isOpen (((z.smooth δ).1.of_le (by simp)).mono subset_closure)
    (WaveEquation.represents d h I δ)

lemma corrected_reg (δ : ℝ) : ContDiffOn ℝ ∞ (corrected d h I δ) g.closed :=
  (WaveTrial.test z.toCircuit δ).1.contDiffOn.add (z.smooth δ).1

lemma neumann (δ : ℝ) : Neumann g.Ω (corrected d h I δ) := by
  intro x hx φ hφ
  have ht := WaveTrial.test z.toCircuit δ
  have he := (ht.1.differentiable (by simp) x).differentiableWithinAt
    (s:=closure g.Ω)
  have hc := (z.smooth δ).1.differentiableOn (by simp) x hx.1
  rw [corrected,(he.hasFDerivWithinAt.add hc.hasFDerivWithinAt).fderivWithin
    ((Wall.domain d.geo).unique _ hx.1),add_apply,PhaseReference.neumann d.geo.isOpen ht x hx φ hφ,
    zero_add]
  exact (z.smooth δ).2.1 x hx φ hφ

lemma residual (δ : ℝ) :
    EqOn (g.residual A h (corrected d h I δ)) (coefficient d h I δ • psi d h I δ) g.Ω := by
  intro x hx
  have he := (z.smooth δ).2.2 x hx
  have hh := z.pos
  simp only [poly,Pi.add_apply,Pi.mul_apply,free,slope,constant,physical_eq d hh,defect,
    Geometry.residual] at he
  have hu := (WaveTrial.test z.toCircuit δ).1.contDiffAt (x:=x)
  have hv := (z.smooth δ).1.contDiffAt (mem_of_superset (d.geo.isOpen.mem_nhds hx) subset_closure)
  rw [Geometry.residual,corrected,lap_add (hu.of_le (by simp)) (hv.of_le (by simp)),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_eq_iff_eq_neg.mp he]
  field_simp
  ring

end Data

end Tangential.WaveEquation
