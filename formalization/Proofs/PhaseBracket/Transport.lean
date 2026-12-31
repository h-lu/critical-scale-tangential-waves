module
public import Proofs.PhaseBracket.Base

/-! A vector field with trace zero in the phase plane differentiates the bracket as a derivation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBracket
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLine
open PhaseDecay hiding wave

variable {U : Set Point} {u v w a : Data} {p : Point} {s t r : ℝ}
  {k : Point → ℝ} {V : Point → Point}

lemma commute (hu : Family U u) (hp : p ∈ U) (hV : DifferentiableAt ℝ V p)
    (q : Point) (s : ℝ) :
    step q (vary V u) p s = vary V (step q u) p s + step (fderiv ℝ V p q) u p s := by
  let f := fun p => u p s
  have hh : ContDiffAt ℝ ∞ f p := hu.param.base.smooth _ hp s
  have hd := (hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun x => fderiv ℝ f x (V x)) p q =
    fderiv ℝ (fun x => fderiv ℝ f x q) p (V p) + _
  rw [fderiv_clm_apply hd hV,fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    fderiv_const_apply,zero_apply,map_zero,zero_add]
  rw [add_comm]
  exact congrArg (· + step (fderiv ℝ V p q) u p s) ((hh.isSymmSndFDerivAt (by simp)).eq _ _)

lemma product (hu : Family U u) (hv : Family U v) (hp : p ∈ U) (q : Point) (s : ℝ) :
    step q (u*v) p s = step q u p s * v p s + u p s * step q v p s := by
  have hh := (hu.param.base.diff hp s).hasFDerivAt.mul (hv.param.base.diff hp s).hasFDerivAt
  rw [step,show (fun x => (u*v) x s) = (fun x => u x s)*(fun x => v x s) from rfl,
    hh.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,step]
  ring

lemma subtract (hu : Family U u) (hv : Family U v) (hp : p ∈ U) (q : Point) (s : ℝ) :
    step q (u-v) p s = step q u p s - step q v p s := by
  have hh := (hu.param.base.diff hp s).hasFDerivAt.sub (hv.param.base.diff hp s).hasFDerivAt
  exact DFunLike.congr_fun hh.fderiv q

structure TraceFree (V : Point → Point) (p : Point) : Prop where
  diff : DifferentiableAt ℝ V p
  first : ∀ q, (fderiv ℝ V p q).1 = 0
  second : ∀ q, (fderiv ℝ V p q).2.1 = 0
  trace : (fderiv ℝ V p ex).2.2.1 + (fderiv ℝ V p ey).2.2.2 = 0

lemma transport (hu : Family U u) (hv : Family U v) (hp : p ∈ U) (hV : TraceFree V p) :
    vary V (bracket u v) p = (bracket (vary V u) v + bracket u (vary V v)) p := by
  funext s
  have hh (w : Data) (q : Point) :=
    project w _ (hV.first q) (hV.second q) p s
  rw [Pi.add_apply,Pi.add_apply,value,value,commute hu hp hV.diff,commute hu hp hV.diff,
    commute hv hp hV.diff,commute hv hp hV.diff,hh,hh,hh,hh]
  rw [show (fderiv ℝ V p ex).2.2.1 = -(fderiv ℝ V p ey).2.2.2 from
    eq_neg_of_add_eq_zero_left hV.trace]
  unfold bracket vary
  rw [subtract ((hu.next ex).mul (hv.next ey)) ((hu.next ey).mul (hv.next ex)) hp,
    product (hu.next ex) (hv.next ey) hp,product (hu.next ey) (hv.next ex) hp]
  ring

end Tangential.PhaseBracket
