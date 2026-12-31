module
public import Proofs.PhaseLaw.Coefficient

/-! Commuting slow, normal and angular derivatives in the original Cartesian coordinates. -/
@[expose] public noncomputable section
namespace Tangential.PhaseLaw
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {p : Point} {u v w a B : Data}
  {k l : Point → ℝ} {t r s : ℝ}

def slowD (u : Data) := step slow u

def angularMap : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap {
    toFun := vector
    map_add' := by
      intro p q
      simp [vector,rot,add_comm]
    map_smul' := by
      intro t p
      simp [vector,rot] }

lemma normal_theta (hu : Regular g c u) (hp : p ∈ band g c) :
    dn (theta u) p = theta (dn u) p :=
  ((hu.family.normal.next hu.family.param hu.family.d.param (vector p)).unique hp).symm

lemma slow_theta (hu : Regular g c u) (hp : p ∈ band g c) :
    slowD (theta u) p = theta (slowD u) p := by
  funext s
  let f := fun p => u p s
  have hh : ContDiffAt ℝ ∞ f p := hu.family.param.base.smooth _ hp s
  have hd := (hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hz : angularMap slow = 0 := by
    change vector slow = 0
    simp [vector,slow,rot]
  change fderiv ℝ (fun q => fderiv ℝ f q (angularMap q)) p slow =
    fderiv ℝ (fun q => fderiv ℝ f q slow) p (angularMap p)
  rw [fderiv_clm_apply hd angularMap.differentiableAt,
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.fderiv,hz,map_zero,fderiv_const_apply,zero_apply,zero_add]
  exact (hh.isSymmSndFDerivAt (by simp)).eq _ _

lemma angular_product (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c) :
    theta (u*v) p = (theta u*v+u*theta v) p := by
  funext s
  have h := (circle (stable g c) hu.family hp s 0).fun_mul (circle (stable g c) hv.family hp s 0)
  have he := circle (stable g c) (hu.mul hv).family hp s 0
  simp only [sweep_zero,Pi.mul_apply] at he h
  exact he.unique h

lemma step_add (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c)
    (q : Point) : step q (u+v) p = step q u p + step q v p := by
  funext s
  simp only [step,Pi.add_apply,fderiv_fun_add (hu.family.param.base.diff hp s)
    (hv.family.param.base.diff hp s),add_apply]

lemma step_smul (hu : Regular g c u) (hp : p ∈ band g c) (t : ℝ) (q : Point) :
    step q (t • u) p = t • step q u p := by
  funext s
  simp only [step,Pi.smul_apply,smul_eq_mul]
  rw [fderiv_const_mul (hu.family.param.base.diff hp s),smul_apply,smul_eq_mul]

lemma normal_add (hu : Regular g c u) (hv : Regular g c v) (hp : p ∈ band g c) :
    dn (u+v) p = dn u p + dn v p := by
  funext s
  exact ((hu.family.normal p hp s).add (hv.family.normal p hp s)).deriv

lemma normal_smul (t : ℝ) (u : Data) : dn (t • u) = t • dn u := by
  funext p s
  exact deriv_const_mul_field (v:=u p) t

end Tangential.PhaseLaw
