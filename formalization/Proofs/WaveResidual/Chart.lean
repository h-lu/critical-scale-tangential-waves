module
public import Proofs.WaveCut.Window

/-! The drift on the phase graph over unscaled arclength. -/
@[expose] public noncomputable section
namespace Tangential.WaveResidual
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial PhaseBound PhaseWindow

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u v w F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {φ : Profile} {Φ : ℝ → Profile}


def track (d : Built g c A I₀) (h I δ : ℝ) (x : Pt) : WPoint :=
  (1,x.1,x.2,polar I (d.approx.tPath h 1 I x.1 + δ))

def sheet (d : Built g c A I₀) (h I δ : ℝ) := PhaseReference.cut d h ∘ track d h I δ

lemma track_mem (z : Circuit d h 1 I n) (δ : ℝ) (x : Pt) :
    track d h I δ x ∈ (PhaseWindow.window I₀).set h :=
  ⟨z.slope,(PhaseDisk.act_eq z.act.1 _).trans_le z.act.2⟩

lemma along (z : Circuit d h 1 I n) (δ : ℝ)
    (hf : DifferentiableAt ℝ φ (track d h I δ x)) :
    drift h (d.K h) φ (track d h I δ x) = h*dx (φ ∘ track d h I δ) x := by
  let α := d.approx.tPath h 1 I x.1 + δ
  have ht : HasDerivAt (fun y => d.approx.tPath h 1 I y + δ)
      (CylPath.rate d h 1 I x.1/h) x.1 :=
    ((Arc.length_der z.rate_smooth.continuous x.1).div_const h).add_const δ
  have hp := (CylColumns.polar_deriv I α).scomp x.1 ht
  have hu : HasDerivAt (fun y => track d h I δ (y,x.2))
      (0,1,0,(CylPath.rate d h 1 I x.1/h) • rot (polar I α)) x.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk
      ((hasDerivAt_const _ _).prodMk hp))
  have he : dx (φ ∘ track d h I δ) x = fderiv ℝ φ (track d h I δ x)
      (0,1,0,(CylPath.rate d h 1 I x.1/h) • rot (polar I α)) :=
    (hf.hasFDerivAt.comp_hasDerivAt x.1 hu).deriv
  rw [he,← smul_eq_mul,← map_smul]
  simp only [drift,track,Prod.smul_mk,mul_zero,smul_eq_mul,mul_one,
    smul_smul,mul_div_cancel₀ _ z.pos.ne',PhaseDisk.act_eq z.act.1,CylPath.rate,α]

lemma from_fast (z : Circuit d h 1 I n) (δ : ℝ) :
    sheet d h I δ = WaveTrial.long d h I δ ∘ fast h := by
  funext x
  simp only [sheet,Function.comp_apply,PhaseReference.cut,Pi.mul_apply,PhaseMetric.mask,track,
    WaveTrial.long,WaveTrial.mask,wave,Approximation.longPoint,fast,mul_div_cancel₀ _ z.pos.ne']

lemma sheet_reg (z : Circuit d h 1 I n) (δ : ℝ) : ContDiff ℝ ∞ (sheet d h I δ) := by
  rw [from_fast z]
  exact (WaveTrial.compact z δ).smooth.reg.comp (by unfold fast; fun_prop)

lemma lifted (z : Circuit d h 1 I n) (δ : ℝ) (hx : x ∈ cover g h) :
    trial d h I δ (chart g h x) = sheet d h I δ x := by
  rw [from_fast z]
  exact ReflectLift.on_tube ⟨d.geo,z.pos⟩ ((WaveTrial.compact z δ).tab z.pos) hx

end Tangential.WaveResidual
