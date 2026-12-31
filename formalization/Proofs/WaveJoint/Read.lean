module
public import Proofs.WaveJoint.Across

/-! From smooth supremum-norm translation jets to continuous mixed derivatives. -/
@[expose] public noncomputable section
namespace Tangential.WaveJoint
open Set Filter MeasureTheory Wall Wall.Flat
open scoped ContDiff Topology RealInnerProductSpace

variable {S O P : Set Pt} {c : Shear} {η ζ f u v F : Field} {z p : Pt} {α β t : ℝ}
    {n k i : ℕ} {a : SupField}

open WaveShift WaveParam WaveResidual
variable {Y₀ Y₁ Y₂ : ℝ → Field} {U Q : ℝ → SupField} {j₀ m : ℕ}

lemma phase_of_uniform (hu : ContDiff ℝ ∞ U) :
    Phase O 0 (fun s => (U s : Field)) := by
  refine ⟨fun p _ => (BoundedContinuousFunction.evalCLM ℝ p : SupField →L[ℝ] ℝ).contDiff.comp hu,fun i => ?_⟩
  have he : Function.uncurry (phaseJet (fun s => (U s : Field)) i) =
      fun p : ℝ × Pt => iteratedDeriv i U p.1 p.2 := by
    funext p
    exact congrFun (linear_iterated (BoundedContinuousFunction.evalCLM ℝ p.2) hu i) p.1
  rw [he,Nat.cast_zero,contDiffOn_zero]
  exact (((iterated_smooth hu i).continuous.comp continuous_fst).eval continuous_snd).continuousOn

lemma xjet (ha : ContDiff ℝ ∞ (Flat.move a)) (i : ℕ) :
    dx^[i] (a : Field) = ⇑(iteratedDeriv i (Flat.move a) 0) := by
  funext p
  have he := congrFun (linear_iterated (BoundedContinuousFunction.evalCLM ℝ p) ha i) 0
  change iteratedDeriv i (fun t => a (p.1+t,p.2)) 0 = _ at he
  rw [iter_x,← show iteratedDeriv i (fun t => a (p.1+t,p.2)) 0 =
      iteratedDeriv i (fun s => a (s,p.2)) p.1 by
    simpa using congrFun (iteratedDeriv_comp_const_add i (fun s => a (s,p.2)) p.1) 0]
  exact he

lemma across_of_uniform (hh : ∀ n, WaveShift.Uniform n U) :
    Across O 0 (fun s => (U s : Field)) := by
  have hd (s) : ContDiff ℝ ∞ (Flat.move (U s)) :=
    contDiff_infty.mpr fun n => Slice.order (hh n) s
  refine ⟨fun s => horiz_of_move (hd s),fun i => ?_⟩
  have he : hor i (fun s => (U s : Field)) =
      fun s => ⇑(iteratedDeriv i (Flat.move (U s)) 0) := funext fun s => xjet (hd s) i
  rw [he]
  exact phase_of_uniform (U:=fun s => iteratedDeriv i (Flat.move (U s)) 0)
    (Slice.phase (hh i) i le_rfl)

end Tangential.WaveJoint
