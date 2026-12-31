module
public import Proofs.PhaseDecay.Interpolation

/-! Rapid decay persists under parameter differentiation for families smooth in the sup norm. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

omit [NormedSpace ℝ E] in
lemma Fast.congr (h : Fast U f) (ho : IsOpen U) (he : EqOn f g U) : Fast U g := by
  intro p hp a ha
  obtain ⟨B,hB,hh⟩ := h p hp a ha
  refine ⟨B,hB,?_⟩
  filter_upwards [ho.mem_nhds hp,hh] with y hy ht
  rwa [← he hy]

lemma Fast.next (h : Fast U f) (v : E)
    (hd : ∀ p ∈ U, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝 p, ∀ s : ℝ,
      DifferentiableAt ℝ (fun y => f y s) x ∧
      DifferentiableAt ℝ (fun y => step v f y s) x ∧
      |step v (step v f) x s| ≤ M) : Fast U (step v f) := by
  intro p hp a ha
  obtain ⟨B,hB,hf⟩ := h p hp (2*a) (by positivity)
  obtain ⟨M,hM,hm⟩ := hd p hp
  obtain ⟨δ,hδ,hx⟩ := along v (U:={x | (∀ s, |f x s| ≤ B * exp (-(2*a)*|s|)) ∧
    ∀ s : ℝ, DifferentiableAt ℝ (fun y => f y s) x ∧
      DifferentiableAt ℝ (fun y => step v f y s) x ∧
      |step v (step v f) x s| ≤ M}) (hf.and hm)
  refine ⟨M*δ+2*B/δ,by positivity,?_⟩
  filter_upwards [hx] with y hy s
  let z := fun t : ℝ => y + t • v
  have line (t : ℝ) : HasDerivAt z v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add y
  have he : 0 < exp (-a*|s|) := exp_pos _
  have hl : exp (-a*|s|) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  have hh := short (f:=fun t => f (z t) s) (g:=fun t => step v f (z t) s) (B:=B)
    hδ he hl (fun t ht => by
      have hq : DifferentiableAt ℝ (fun y => f y s) (z t) := ((hy t ht).2 s).1
      exact hq.hasFDerivAt.comp_hasDerivAt t (line t))
    (fun t ht => by
      have hq : DifferentiableAt ℝ (fun y => step v f y s) (z t) := ((hy t ht).2 s).2.1
      exact ⟨_,hq.hasFDerivAt.comp_hasDerivAt t (line t),((hy t ht).2 s).2.2⟩) (fun t ht => by
        rw [sq,← exp_add,show -a*|s| + -a*|s| = -(2*a)*|s| by ring]
        exact (hy t ht).1 s) hM
  simpa only [z,zero_smul,add_zero] using hh

def trace (X : E → SupField) (p : E) (s : ℝ) := X p (s,0)
def tangent (v : E) (X : E → SupField) (p : E) := fderiv ℝ X p v

variable {X : E → SupField}

lemma eval (hx : DifferentiableAt ℝ X p) (v : E) (s : ℝ) :
    step v (trace X) p s = trace (tangent v X) p s := by
  exact congrArg (fun l : E →L[ℝ] ℝ => l v)
    (((BoundedContinuousFunction.evalCLM ℝ (β:=ℝ) (s,(0:ℝ))).hasFDerivAt.comp p hx.hasFDerivAt).fderiv)

lemma smooth_tangent (hx : ContDiffAt ℝ ∞ X p) (v : E) :
    ContDiffAt ℝ ∞ (tangent v X) p :=
  (hx.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const

lemma smooth_trace (hx : ContDiffAt ℝ ∞ X p) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun y => trace X y s) p :=
  (BoundedContinuousFunction.evalCLM ℝ (β:=ℝ) (s,(0:ℝ))).contDiff.contDiffAt.comp p hx

end Tangential.PhaseDecay
