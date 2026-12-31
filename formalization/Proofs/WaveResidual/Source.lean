module
public import Proofs.WaveResidual.Variation

/-! The true normalized phase derivative is a quasimode of the physical Neumann operator. -/
@[expose] public noncomputable section
namespace Tangential.WaveResidual
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {φ : Profile} {Φ : ℝ → Profile}


def load (d : Built g c A I₀) (h I δ : ℝ) := g.P h (state d h I δ) (psi d h I δ)

lemma identity (z : Circuit d h 1 I n) (δ : ℝ) :
    phaseDeriv (defect d h I) δ = √(2*I) • load d h I δ := by
  have ht : Joint (trial d h I) := WaveTrial.smooth z
  have he : phaseDeriv (trial d h I) δ = √(2*I) • psi d h I δ :=
    funext fun x => (phase_derivative z δ x).deriv
  funext x
  have hp : phaseDeriv (defect d h I) δ x =
      g.P h (state d h I δ) (phaseDeriv (trial d h I) δ) x :=
    (ht.residual_d g A z.pos δ x).deriv
  rw [hp,he,Pi.smul_apply,load,Geometry.P,Geometry.P,lap_smul,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

lemma radius (hh : h ∈ Ioc (0:ℝ) 1) (hP : 0 < P) (hi : h^P ≤ I) :
    h^P ≤ √(2*I) := by
  have hp := Real.rpow_pos_of_pos hh.1 P
  have hs := Real.rpow_le_one hh.1.le hh.2 hP.le
  exact Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact (mul_le_of_le_one_right hp.le hs).trans (by linarith))

lemma jet_one (Y : ℝ → Field) (δ : ℝ) : phaseJet Y 1 δ = phaseDeriv Y δ := by
  ext x; rw [phaseJet,iteratedDeriv_one]; rfl

lemma jet_zero (Y : ℝ → Field) (δ : ℝ) : phaseJet Y 0 δ = Y δ := by
  ext x; rw [phaseJet,iteratedDeriv_zero]

theorem source (d : Built g c A I₀) (hP : 0 < P) :
    Flat fun e h => ∀ I n, Circuit d h 1 I n → h^P ≤ I → ∀ δ x, |load d h I δ x| ≤ e := by
  intro m hm
  obtain ⟨C,hC,hb⟩ := flat d 1 (m+P) (by positivity)
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp hb,Wall.Jet.small_one] with h hu hh I n z hi δ x
  have he := hu I n z δ x
  rw [jet_one,identity z,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    Real.rpow_add z.pos,← mul_assoc,mul_comm (C*h^m)] at he
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (radius hh hP hi)
    (abs_nonneg _)).trans he) (Real.rpow_pos_of_pos z.pos P)

lemma load_reg (z : Circuit d h 1 I n) (hv : Guard d h I δ C) :
    ContDiffOn ℝ ∞ (load d h I δ) g.closed := by
  have hu := (phase_test z δ).1
  have he : ContDiff ℝ ∞ (lap (psi d h I δ)) :=
    (dx_smooth (dx_smooth hu)).add (dy_smooth (dy_smooth hu))
  have hf : ContDiffOn ℝ ∞ (potential d h I δ) g.closed :=
    (contDiffOn_const.mul (hv.reg.sub d.geo.2.2.2.2.1)).div_const _
  exact (contDiffOn_const.mul he.contDiffOn).add (hf.mul hu.contDiffOn)

end Tangential.WaveResidual
