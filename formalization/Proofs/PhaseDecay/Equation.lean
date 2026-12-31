module
public import Proofs.PhaseDecay.Bootstrap

/-! The full mixed estimates for a semilinear normal equation or forced linear equation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable [FiniteDimensional ℝ E] {V : E → E} {γ : E → ℝ → E} {w : E → Line}

lemma Flow.equation (h : Flow U V γ) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p)
    (hu : IsUpper u) (hf : Param U f)
    (hs : ∀ p ∈ U, ContDiff ℝ 2 (orbit γ k f p))
    (he : ∀ p ∈ U, ∀ s, Tangential.lap (orbit γ k f p) (s,0) = 2*u s*f p s - g p s)
    (hg : ∀ n, Depth U n f → Depth U n g) : Family U f := by
  have hm (p) (hp : p ∈ U) : ContDiff ℝ 2 (f p) := by
    have ht := (hs p hp).comp
      ((contDiff_id (E:=ℝ)).prodMk (contDiff_const (c:=(0:ℝ))))
    simpa only [orbit,Function.comp_def,id_eq,mul_zero,h.start p hp] using ht
  refine bootstrap hf (fun p hp s =>
    ((hm p hp).differentiable (by simp) s).hasDerivAt) ?_
    (fun n hh => (h.rule hk hu hh).sub (hg n hh))
  intro p hp s
  have ht := ((hm p hp).deriv' (n:=1)).differentiable (by simp) s
  have he' := he p hp s
  rw [h.lap hf hp] at he'
  change HasDerivAt (_root_.deriv (f p)) _ s
  convert ht.hasDerivAt using 1
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,scalar,stretchLine,smul_eq_mul]
  change _ = dn (dn f) p s
  linarith only [he']

theorem Flow.wave (h : Flow U V γ) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p)
    (hu : IsUpper u) (hf : Param U f)
    (he : ∀ p ∈ U, DeficitPDE u (orbit γ k f p)) : Family U f := by
  refine h.equation hk hu hf (fun p hp => (he p hp).1) ?_ (fun _ hh => hh.mul hh)
  intro p hp s
  have hw := (he p hp).2 (s,0)
  simp only [Pi.mul_apply]
  have ho : orbit γ k f p (s,0) = f p s := by simp [orbit,h.start p hp]
  rw [ho] at hw
  dsimp only at hw
  linarith only [hw]

theorem Flow.linear (h : Flow U V γ) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p)
    (hu : IsUpper u) (hf : Param U f) (hw : Family U w) (hg : Family U g)
    (hs : ∀ p ∈ U, ContDiff ℝ 2 (orbit γ k f p))
    (he : ∀ p ∈ U, ∀ s, Tangential.lap (orbit γ k f p) (s,0) = 2*(u s-w p s)*f p s - g p s) :
    Family U f := by
  refine h.equation hk hu hf hs ?_ (fun n hh => (((hw n).mul hh).const_mul 2).add (hg n))
  intro p hp s
  rw [he p hp]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

end Tangential.PhaseDecay
