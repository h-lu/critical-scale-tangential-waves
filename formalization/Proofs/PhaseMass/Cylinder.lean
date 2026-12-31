module
public import Proofs.PhaseJoint.Pull

/-! Smooth fast families on the Euclidean cover of a periodic cylinder. -/
@[expose] public noncomputable section
namespace Tangential.PhaseMass
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseDecay
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E × ℝ → Line} {p q v : E} {a t s T : ℝ}

def field (f : E × ℝ → Line) (p : E) : Field := fun z => f (p,z.2) z.1

structure Bundle (U : Set E) (T : ℝ) (f : E × ℝ → Line) : Prop where
  pos : 0 < T
  family : Family (U ×ˢ univ) f
  period : ∀ p ∈ U, ∀ t, f (p,t+T) = f (p,t)

namespace Bundle

variable (h : Bundle U T f)
include h

lemma opened : IsOpen U := by
  let a := fun x : E => (x,(0:ℝ))
  have ht : Continuous a := by unfold a; fun_prop
  exact (show a ⁻¹' (U ×ˢ univ) = U by ext; simp [a]) ▸ h.family.opened.preimage ht

lemma smooth [FiniteDimensional ℝ E] (hp : p ∈ U) : ContDiff ℝ ∞ (field f p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (PhaseJoint.smoothAt h.family (p:=(p,z.2)) ⟨hp,mem_univ _⟩ z.1).comp z
    (f:=fun y : Pt => ((p,y.2),y.1)) (by fun_prop)

lemma periodic (hp : p ∈ U) : Period (field f p) T :=
  funext fun z => congrFun (h.period p hp z.2) z.1

lemma decay (hp : p ∈ U) : Rates.Rapid (fun _ : Unit => field f p) := by
  intro a ha
  obtain ⟨B,hB,hb⟩ := PhaseJoint.collect (isCompact_Icc (a:=(0:ℝ)) (b:=T))
    (P:=fun B t => ∀ s, |f (p,t) s| ≤ B*exp (-a*|s|))
    (fun h _ he s => (he s).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)) (by
      intro t _
      obtain ⟨B,hB,hh⟩ := h.family.param.fast (p,t) ⟨hp,mem_univ t⟩ a ha
      exact ⟨B,hB,(continuous_const.prodMk continuous_id).continuousAt.eventually hh⟩)
  have he : Function.Periodic (fun t => f (p,t)) T := h.period p hp
  have hr := he.image_Icc h.pos 0
  rw [zero_add] at hr
  refine ⟨B,hB,fun _ z => ?_⟩
  obtain ⟨t,ht,he⟩ := (hr.symm ▸ mem_range_self z.2 :
    f (p,z.2) ∈ (fun t => f (p,t)) '' Icc 0 T)
  exact (congrArg abs (congrFun he z.1)).symm.trans_le (hb t ht z.1)

lemma normal : Bundle U T (dn f) :=
  ⟨h.pos,h.family.d,fun p hp t => congrArg deriv (h.period p hp t)⟩

lemma step_period (v : E × ℝ) (hp : p ∈ U) (t : ℝ) :
    step v f (p,t+T) = step v f (p,t) := by
  funext s
  have he : (fun x : E × ℝ => f (x+(0,T)) s) =ᶠ[𝓝 (p,t)] fun x => f x s := by
    filter_upwards [continuousAt_fst.eventually (h.opened.mem_nhds hp)] with x hx
    change f (x.1+0,x.2+T) s = _
    rw [add_zero,h.period _ hx]
  have hd := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp_add_right (f:=fun y => f y s)] at hd
  simpa only [step,Prod.mk_add_mk,add_zero] using!
    congrArg (fun l : E × ℝ →L[ℝ] ℝ => l v) hd

lemma diff [FiniteDimensional ℝ E] (v : E × ℝ) : Bundle U T (step v f) :=
  ⟨h.pos,h.family.next v,fun _ hp => h.step_period v hp⟩

end Bundle

end Tangential.PhaseMass
