module
public import Proofs.PhaseBracket.Normal

/-! Commuting radial and angular differentiation in the flux. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

def rad : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap {
    toFun := PhaseOrbit.radial
    map_add' := by intro p q; simp [PhaseOrbit.radial]
    map_smul' := by intro a p; simp [PhaseOrbit.radial] }

lemma radial_smooth (p : Point) : ContDiffAt ℝ ∞ PhaseOrbit.radial p :=
  rad.contDiff.contDiffAt

lemma radial_family (hu : Family U u) : Family U (vary PhaseOrbit.radial u) :=
  hu.field fun p _ => radial_smooth p

lemma interchange (hu : Family U u) (hp : p ∈ U) :
    vary PhaseOrbit.radial (theta u) p = theta (vary PhaseOrbit.radial u) p := by
  funext s
  let f := fun p => u p s
  have hh : ContDiffAt ℝ ∞ f p := hu.param.base.smooth _ hp s
  have hd := (hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun x => fderiv ℝ f x (PhaseLaw.angularMap x)) p (rad p) =
    fderiv ℝ (fun x => fderiv ℝ f x (rad x)) p (PhaseLaw.angularMap p)
  rw [fderiv_clm_apply hd PhaseLaw.angularMap.differentiableAt,
    fderiv_clm_apply hd rad.differentiableAt]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.fderiv]
  rw [(hh.isSymmSndFDerivAt (by simp)).eq]
  rfl

lemma flux_direction (hs : Stable U) (hu : Family U u) (hv : Family U v) (hp : p ∈ U) :
    fderiv ℝ (PhaseLaw.flux u v) p (PhaseOrbit.radial p) =
      mean (vary PhaseOrbit.radial v) (theta u) p - mean (vary PhaseOrbit.radial u) (theta v) p := by
  have ha := mean_angular hs hv (radial_family hu) hp
  have he : EqOn (vary PhaseOrbit.radial (theta u)) (theta (vary PhaseOrbit.radial u)) U :=
    fun _ hq => interchange hu hq
  rw [PhaseLaw.flux,mean_d hs hv (angular_family hu) hp radial_covariant
    (fun p _ => radial_smooth p),PhaseLaw.mean_right hs he hp,
    mean_comm (vary PhaseOrbit.radial u) (theta v)]
  linarith

end Tangential.PhaseBracket
