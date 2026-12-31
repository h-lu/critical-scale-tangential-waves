module
public import Proofs.Implicit.Regular

/-! Factoring out the small forcing before solving the universal quadratic equation. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Op E

def model (p : Op (Op E) × Op E) : Op E := p.2 - p.1 (1 + p.2) * (1 + p.2)

lemma analytic : AnalyticAt ℝ (model (E:=E)) 0 := by
  have hs : AnalyticAt ℝ (fun p : Op (Op E) × Op E => 1 + p.2) 0 :=
    analyticAt_const.add (analytic_snd _)
  exact (analytic_snd _).sub ((analytic_eval (analytic_fst _) hs).mul hs)

lemma germ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∃ B : Op (Op E) → Op E, AnalyticAt ℝ B 0 ∧
      ∀ᶠ T in 𝓝 (0 : Op (Op E)), B T = 1 + T (B T) * B T := by
  have hd : HasFDerivAt (fun v : Op E => model (0,v)) (1 : Op (Op E)) 0 := by
    simp only [model,zero_apply,zero_mul,sub_zero]
    exact hasFDerivAt_id _
  obtain ⟨f,hf⟩ := implicit_chart analytic (by simp [model]) hd isUnit_one
  refine ⟨fun T => 1 + f T,analyticAt_const.add hf.analytic,?_⟩
  filter_upwards [hf.root] with T ht
  exact congrArg (1 + ·) (sub_eq_zero.mp ht)

def input (Q : Bil E) (x : E) : Op (Op E) :=
  Q.comp (ContinuousLinearMap.apply ℝ E x)

def solve (B : Op (Op E) → Op E) (A : Op E) (Q : Bil E) (f : E) : E :=
  let x := A.inverse f
  let R := (ContinuousLinearMap.compL ℝ E E E A.inverse).comp Q
  B (input R x) x

lemma equation {A : Op E} (ha : A.IsInvertible) (B : Op (Op E) → Op E) (Q : Bil E) (f : E)
    (hb : let T := input ((ContinuousLinearMap.compL ℝ E E E A.inverse).comp Q) (A.inverse f)
          B T = 1 + T (B T) * B T) :
    A (solve B A Q f) = f + Q (solve B A Q f) (solve B A Q f) := by
  let x := A.inverse f
  let T := input ((ContinuousLinearMap.compL ℝ E E E A.inverse).comp Q) x
  have he : solve B A Q f = x + A.inverse (Q (solve B A Q f) (solve B A Q f)) :=
    DFunLike.congr_fun (show B T = 1 + T (B T) * B T from hb) x
  nth_rw 1 [he]
  rw [map_add,show A x = f from (ha.inverse_apply_eq.mp rfl).symm,
    show A (A.inverse _) = _ from (ha.inverse_apply_eq.mp rfl).symm]

end Tangential.WaveGerm
