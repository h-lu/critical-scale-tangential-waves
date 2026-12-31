module
public import Proofs.Shear.Axes

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

structure Shear where
  axes : Axes
  origin : Pt
  b : ℝ → ℝ
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b

namespace Shear
variable (c : Shear)

def φ : Pt ≃ₜ Pt where
  toFun p := c.axes.rot (p.1,p.2+c.b p.1) + c.origin
  invFun z := let p := c.axes.rot.symm (z-c.origin); (p.1,p.2-c.b p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp only [sub_add_cancel,Prod.mk.eta,ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := by have := c.smooth.continuous; fun_prop
  continuous_invFun := by have := c.smooth.continuous; dsimp; fun_prop

lemma apply (p : Pt) : c.φ p = c.axes.rot (p.1,p.2+c.b p.1) + c.origin := rfl
lemma symm (z : Pt) : c.φ.symm z =
    ((c.axes.rot.symm (z-c.origin)).1,(c.axes.rot.symm (z-c.origin)).2 -
      c.b (c.axes.rot.symm (z-c.origin)).1) := rfl

lemma direct : ContDiff ℝ ∞ c.φ := by
  simp only [show ⇑c.φ = _ from funext c.apply]
  have := c.smooth
  fun_prop
lemma back : ContDiff ℝ ∞ c.φ.symm := by
  simp only [show ⇑c.φ.symm = _ from funext c.symm]
  have := c.smooth
  fun_prop

lemma preserves : MeasurePreserving c.φ volume volume := by
  have hp : MeasurePreserving (fun p : Pt => (p.1,p.2+c.b p.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=fun x y => y+c.b x) (by
        unfold Function.uncurry; exact (continuous_snd.add
          (c.smooth.continuous.comp continuous_fst)).measurable)
      (Eventually.of_forall fun x => (measurePreserving_add_right volume (c.b x)).map_eq)
  exact (measurePreserving_add_right volume c.origin).comp (c.axes.volume.comp hp)

lemma preserves_back : MeasurePreserving c.φ.symm volume volume :=
  MeasurePreserving.symm c.φ.toMeasurableEquiv c.preserves

lemma compact_deriv (n : ℕ) : HasCompactSupport (deriv^[n] (deriv c.b)) := by
  induction n with
  | zero => exact c.compact.deriv
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.deriv

def level (n : ℕ) : SupField :=
  let hd := (ContDiff.iterate_deriv n c.smooth.deriv').continuous
  let hk := (c.compact_deriv n).exists_bound_of_continuous hd
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p : Pt => deriv^[n] (deriv c.b) p.1)
    (hd.comp continuous_fst) hk.choose (fun p => hk.choose_spec p.1)
def a := c.level 0
lemma a_eq (p : Pt) : c.a p = deriv c.b p.1 := rfl
lemma coeff : ContDiff ℝ ∞ (c.a : Field) := c.smooth.deriv'.comp contDiff_fst
lemma moving : ContDiff ℝ ∞ (Flat.move c.a) := by
  apply Flat.smooth_move c.level _ 0
  intro i
  have hd := ContDiff.iterate_deriv i c.smooth.deriv'
  apply Flat.step_of_dx ((hd.comp contDiff_fst).differentiable (by simp))
  ext p
  change deriv (deriv^[i] (deriv c.b)) p.1 = deriv^[i+1] (deriv c.b) p.1
  rw [Function.iterate_succ_apply']

end Shear

end Tangential.Wall
