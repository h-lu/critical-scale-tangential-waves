module
public import Proofs.PhaseDecay.Window

/-! A second normal derivative estimate gives the missing first normal derivative with no loss of weight. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {u : E → Line}

lemma reconstruct {f u g : Line} (hf : ∀ s, HasDerivAt f (u s) s)
    (hu : ∀ s, HasDerivAt u (g s) s) (hg : Continuous g) (s : ℝ) :
    u s = f (s+1) - f s - ∫ t in (0:ℝ)..1, (1-t)*g (s+t) := by
  have hc : Continuous (fun t => s+t) := by fun_prop
  have hk (t : ℝ) : HasDerivAt (fun v => s+v) 1 t := (hasDerivAt_id' t).const_add s
  have hf' (t : ℝ) : HasDerivAt (fun v => f (s+v)) (u (s+t)) t := by
    simpa only [Function.comp_def,mul_one] using (hf (s+t)).comp t (hk t)
  have hu' (t : ℝ) : HasDerivAt (fun v => u (s+v)) (g (s+t)) t := by
    simpa only [Function.comp_def,mul_one] using (hu (s+t)).comp t (hk t)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=fun t => 1-t) (u':=fun _ => -1) (a:=(0:ℝ)) (b:=1)
    (fun t _ => (hasDerivAt_id' t).const_sub 1)
    (fun t _ => hu' t) intervalIntegrable_const ((hg.comp hc).intervalIntegrable _ _)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => hf' t) ((continuous_iff_continuousAt.mpr
      (fun t => (hu' t).continuousAt)).intervalIntegrable _ _)
  simp only [sub_self,zero_mul,sub_zero,one_mul,zero_sub,add_zero,neg_one_mul,
    intervalIntegral.integral_neg] at hi ht
  linarith only [hi,ht]

lemma Normal.recover [FiniteDimensional ℝ E] (hu : Normal U f u) (hg : Normal U u g)
    (h : Param U f) (k : Param U g) : Param U u := by
  refine (((h.slide 1).sub h).sub k.average_param).congr ?_
  intro p hp
  funext s
  simp only [slide,Pi.sub_apply,average,add_comm (1:ℝ) s]
  exact (reconstruct (hu p hp) (hg p hp) (k.base.normal_cont hp) s).symm

end Tangential.PhaseDecay
