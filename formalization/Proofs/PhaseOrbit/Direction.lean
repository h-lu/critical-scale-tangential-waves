module
public import Proofs.PhaseOrbit.Mean

/-! Differentiation under the angular average in covariant parameter directions. -/
@[expose] public noncomputable section
namespace Tangential.PhaseOrbit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk PhaseDecay PhasePath
open scoped RealInnerProductSpace

variable {g : Geometry} {c : Cells} {F : ℝ → Field} {P : Line}
  {p q : Point} {U : Set Point} {u v w : Data} {I α β s t : ℝ} {Z : Pt}

def sweepL (t : ℝ) : Point →L[ℝ] Point :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => sweep p t
    map_add' := by
      intro p q
      simp only [sweep,spin,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk]
      congr 2; congr 1 <;> ring
    map_smul' := by
      intro a p
      simp only [sweep,spin,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_eq_mul,
        RingHom.id_apply]
      congr 2; congr 1 <;> ring }

def Covariant (V : Point → Point) := ∀ p t, sweep (V p) t = V (sweep p t)

lemma vector_covariant : Covariant vector := by
  intro p t
  simp only [vector,sweep,spin,rot]
  congr 3 <;> ring

def radial (p : Point) : Point := (0,0,p.2.2)
def slow : Point := (0,1,0)

lemma radial_covariant : Covariant radial := fun _ _ => rfl
lemma slow_covariant : Covariant (fun _ => slow) := fun _ _ => origin _ _ _

variable {V : Point → Point} (hs : Stable U) (hu : Family U u)
include hs hu

lemma lift_step (hp : p ∈ U) (k t s : ℝ) (q : Point) :
    PhaseMass.d q (lift k u) (p,t) s = step (sweep q (k*t)) u (sweep p (k*t)) s := by
  let A := fun x : Point × ℝ => sweep x.1 (k*x.2)
  have ha : DifferentiableAt ℝ A (p,t) := by unfold A sweep spin; fun_prop
  have hb : HasFDerivAt (fun x : Point => A (x,t)) (sweepL (k*t)) p :=
    (sweepL (k*t)).hasFDerivAt
  have hh := HasFDerivAt.comp (g:=A) (f:=fun x => (x,t)) p ha.hasFDerivAt
    ((hasFDerivAt_id p (𝕜:=ℝ)).prodMk (hasFDerivAt_const t p (𝕜:=ℝ)))
  have he : fderiv ℝ A (p,t) (q,0) = sweep q (k*t) :=
    DFunLike.congr_fun (hh.unique hb) q
  have hv := (hu.param.base.diff (hs p hp (k*t)) s).hasFDerivAt.comp (p,t) ha.hasFDerivAt
  change fderiv ℝ ((fun y => u y s) ∘ A) (p,t) (q,0) = _
  rw [hv.fderiv,ContinuousLinearMap.comp_apply,he]
  rfl

lemma coeff_d (hp : p ∈ U) (hc : Covariant V) :
    fderiv ℝ (coeff u) p (V p) = coeff (vary V u) p := by
  rw [coeff,(circle_bundle hs hu).fderiv_apply hp]
  apply congrArg D.embed
  apply congrArg (PhaseMass.embedD tau)
  funext z
  rw [PhaseMass.field,lift_step hs hu hp,hc]
  rfl

lemma mean_d (hv : Family U v) (hp : p ∈ U) (hc : Covariant V)
    (hd : ∀ p ∈ U, ContDiffAt ℝ ∞ V p) :
    fderiv ℝ (mean u v) p (V p) = mean (vary V u) v p + mean u (vary V v) p := by
  have he : mean u v =ᶠ[𝓝 p] fun q => ⟪coeff u q,coeff v q⟫ / tau := by
    filter_upwards [hu.opened.mem_nhds hp] with q hq using mean_eq hs hu hv hq
  have hx := ((coeff_smooth hs hu hp).differentiableAt (by simp)).hasFDerivAt
  have hy := ((coeff_smooth hs hv hp).differentiableAt (by simp)).hasFDerivAt
  have hu' : Family U (vary V u) := fun n => Stage.vary (hu n) hd
  have hv' : Family U (vary V v) := fun n => Stage.vary (hv n) hd
  rw [he.fderiv_eq (𝕜:=ℝ),
    mean_eq hs hu' hv hp,mean_eq hs hu hv' hp]
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const (hx.inner ℝ hy).differentiableAt]
  simp only [smul_apply,smul_eq_mul,
    fderiv_inner_apply ℝ hx.differentiableAt hy.differentiableAt]
  rw [coeff_d hs hu hp hc,coeff_d hs hv hp hc]
  ring

end Tangential.PhaseOrbit
