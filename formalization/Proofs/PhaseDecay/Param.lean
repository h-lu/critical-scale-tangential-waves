module
public import Proofs.PhaseDecay.Derivative

/-! Smooth parameter families with continuous, rapidly decreasing directional derivatives. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

structure Base (U : Set E) (f : E → Line) : Prop where
  opened : IsOpen U
  smooth : ∀ p ∈ U, ∀ s, ContDiffAt ℝ ∞ (fun y => f y s) p
  joint : ContinuousOn (Function.uncurry f) (U ×ˢ univ)
  fast : Fast U f

def Order (U : Set E) : ℕ → (E → Line) → Prop
  | 0,f => Base U f
  | n+1,f => Order U n f ∧ ∀ v, Order U n (step v f)

def Param (U : Set E) (f : E → Line) : Prop := ∀ n, Order U n f

variable {n : ℕ}
lemma Order.base (h : Order U n f) : Base U f := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma Base.at_point (h : Base U f) (hp : p ∈ U) (s : ℝ) :
    ContinuousAt (Function.uncurry f) (p,s) :=
  h.joint.continuousAt ((h.opened.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩)

lemma Base.diff (h : Base U f) (hp : p ∈ U) (s : ℝ) :
    DifferentiableAt ℝ (fun y => f y s) p :=
  (h.smooth p hp s).differentiableAt (by simp)

lemma step_congr (ho : IsOpen U) (he : EqOn f g U) (v : E) :
    EqOn (step v f) (step v g) U := by
  intro y hy
  funext s
  have hf : (fun p => f p s) =ᶠ[𝓝 y] (fun p => g p s) := by
    filter_upwards [ho.mem_nhds hy] with x hx using congrFun (he hx) s
  exact congrArg (fun l : E →L[ℝ] ℝ => l v) (hf.fderiv_eq (𝕜:=ℝ))

lemma Base.congr (h : Base U f) (he : EqOn f g U) : Base U g := by
  refine ⟨h.opened,fun p hp s => (h.smooth p hp s).congr_of_eventuallyEq ?_,
    h.joint.congr ?_,h.fast.congr h.opened he⟩
  · filter_upwards [h.opened.mem_nhds hp] with x hx using congrFun (he hx).symm s
  exact fun z hz => congrFun (he hz.1).symm z.2

lemma Order.congr (h : Order U n f) (he : EqOn f g U) : Order U n g := by
  induction n generalizing f g with
  | zero => exact h.base.congr he
  | succ n ih => exact ⟨ih h.1 he,fun v => ih (h.2 v) (step_congr h.base.opened he v)⟩

namespace Param

lemma base (h : Param U f) : Base U f := h 0
lemma opened (h : Param U f) : IsOpen U := h.base.opened
lemma fast (h : Param U f) : Fast U f := h.base.fast
lemma next (h : Param U f) (v : E) : Param U (step v f) := fun n => (h (n+1)).2 v
lemma congr (h : Param U f) (he : EqOn f g U) : Param U g := fun n => (h n).congr he

lemma build (hf : Base U f) (hd : ∀ v, Param U (step v f)) : Param U f := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih => exact ⟨ih,fun v => hd v n⟩

end Param

variable {X : E → SupField}

lemma step_trace (ho : IsOpen U) (hx : ∀ p ∈ U, ContDiffAt ℝ ∞ X p)
    (hf : Fast U (trace X)) (v : E) : Fast U (trace (tangent v X)) := by
  have he : EqOn (step v (trace X)) (trace (tangent v X)) U :=
    fun p hp => funext (eval ((hx p hp).differentiableAt (by simp)) v)
  refine Fast.congr (hf.next v ?_) ho he
  intro p hp
  let Y := tangent v X
  have hy : ∀ p ∈ U, ContDiffAt ℝ ∞ Y p := fun q hq => smooth_tangent (hx q hq) v
  let M := ‖tangent v Y p‖
  refine ⟨M+1,by unfold M; positivity,?_⟩
  filter_upwards [ho.mem_nhds hp,(smooth_tangent (hy p hp) v).continuousAt.norm.eventually
    (ge_mem_nhds (lt_add_one M))] with q hq hM s
  have hd := (smooth_trace (hy q hq) s).differentiableAt (by simp)
  refine ⟨(smooth_trace (hx q hq) s).differentiableAt (by simp),hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [ho.mem_nhds hq] with y hy' using congrFun (he hy') s
  rw [congrFun (step_congr ho he v hq) s,eval ((hy q hq).differentiableAt (by simp))]
  exact ((tangent v Y q).norm_coe_le_norm _).trans hM

theorem of_sup (ho : IsOpen U) (hx : ∀ p ∈ U, ContDiffAt ℝ ∞ X p)
    (hf : Fast U (trace X)) : Param U (trace X) := by
  intro n
  induction n generalizing X with
  | zero =>
    refine ⟨ho,fun p hp => smooth_trace (hx p hp),fun z hz => ?_,hf⟩
    exact (((hx z.1 hz.1).continuousAt.comp (continuousAt_fst (p:=z))).eval
      (continuousAt_snd.prodMk (continuousAt_const (y:=(0:ℝ))))).continuousWithinAt
  | succ n ih =>
    refine ⟨ih hx hf,fun v => (ih (fun p hp => smooth_tangent (hx p hp) v)
      (step_trace ho hx hf v)).congr ?_⟩
    exact fun p hp => (funext (eval ((hx p hp).differentiableAt (by simp)) v)).symm

end Tangential.PhaseDecay
