module
public import Proofs.PhaseDecay.Integral

/-! Commutation of normal and parameter derivatives via the fundamental theorem of calculus. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

def Normal (U : Set E) (f g : E → Line) : Prop :=
  ∀ y ∈ U, ∀ s, HasDerivAt (f y) (g y s) s

def dn (f : E → Line) : E → Line := fun p => deriv (f p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Normal.unique (h : Normal U f g) : EqOn g (dn f) U :=
  fun p hp => funext fun s => (h p hp s).deriv.symm

lemma Normal.sum (h : Normal U f g) (k : Param U g)
    (hp : p ∈ U) (s : ℝ) : f p s = f p 0 + ∫ r in (0:ℝ)..s, g p r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h p hp r)
    ((k.base.normal_cont hp).intervalIntegrable _ _)]
  ring

variable [FiniteDimensional ℝ E]

lemma Normal.next (h : Normal U f g) (hf : Param U f) (hg : Param U g) (v : E) :
    Normal U (step v f) (step v g) := by
  intro p hp s
  have he : step v f p = fun t => step v f p 0 + ∫ r in (0:ℝ)..t, step v g p r := by
    funext t
    have he : (fun x => f x t) =ᶠ[𝓝 p] (fun x => f x 0 + ∫ r in (0:ℝ)..t, g x r) := by
      filter_upwards [hf.opened.mem_nhds hp] with y hy using h.sum hg hy t
    rw [step,he.fderiv_eq,fderiv_fun_add (hf.base.diff hp 0) (hg.integral hp 0 t).differentiableAt,
      add_apply,hg.step_integral hp 0 t v]
    rfl
  have hc := (hg.next v).base.normal_cont hp
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

end Tangential.PhaseDecay
