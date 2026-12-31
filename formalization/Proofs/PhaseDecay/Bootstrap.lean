module
public import Proofs.PhaseDecay.Vector

/-! Normal bootstrap from the equation, using the angular vector field on parameter space. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable [FiniteDimensional ℝ E]

lemma bootstrap (h : Param U f) (hd : Normal U f (dn f))
    (he : Normal U (dn f) g) (hm : ∀ n, Depth U n f → Depth U n g) :
    Family U f := by
  have hf := he.recover (hu:=hd) h (hm 0 h)
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    refine up ih hd ?_
    cases n with
    | zero => exact hf
    | succ n => exact up ih.d he (hm _ ih.lower)

variable {V : E → E} {γ : E → ℝ → E}

structure Flow (U : Set E) (V : E → E) (γ : E → ℝ → E) : Prop where
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ V x
  stable : ∀ x ∈ U, ∀ t, γ x t ∈ U
  start : ∀ x ∈ U, γ x 0 = x
  deriv : ∀ x ∈ U, ∀ t, HasDerivAt (γ x) (V (γ x t)) t

def orbit (γ : E → ℝ → E) (k : E → ℝ) (f : E → Line) (p : E) : Field :=
  fun z => f (γ p (k p*z.2)) z.1

omit [FiniteDimensional ℝ E] in
lemma Flow.angular (h : Flow U V γ) (hf : Param U f)
    (hp : p ∈ U) (k : E → ℝ) :
    dy (orbit γ k f p) = k p • orbit γ k (vary V f) p := by
  funext z
  have ht : HasDerivAt (fun t => k p*t) (k p) z.2 := by
    simpa using (hasDerivAt_id' z.2).const_mul (k p)
  have hh := (h.deriv p hp (k p*z.2)).scomp z.2 ht
  have he := (hf.base.diff (h.stable p hp (k p*z.2)) z.1).hasFDerivAt.comp_hasDerivAt z.2 hh
  simpa only [dy,orbit,Function.comp_def,map_smul,Pi.smul_apply,vary,step] using he.deriv

lemma Flow.lap (h : Flow U V γ) (hf : Param U f)
    (hp : p ∈ U) (k : E → ℝ) (s : ℝ) :
    lap (orbit γ k f p) (s,0) =
      dn (dn f) p s + k p ^ 2 * vary V (vary V f) p s := by
  have ht : Param U (vary V f) := Stage.vary (n:=0) hf h.smooth
  rw [Tangential.lap,h.angular hf hp,dy_smul,h.angular ht hp,smul_smul,← sq]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dx,orbit,mul_zero,h.start p hp]
  rfl

lemma Flow.rule (h : Flow U V γ) (hk : ∀ p ∈ U, ContDiffAt ℝ ∞ k p)
    (hu : IsUpper u) (hf : Depth U n f) :
    Depth U n ((2:ℝ) • (stretchLine u*f) -
      scalar (fun p => k p ^ 2)*vary V (vary V f)) :=
  (((upper_power hf.base.opened hu n).times hf).const_mul _).sub
    (((hf.vary h.smooth).vary h.smooth).scale fun p hp => (hk p hp).pow 2)

end Tangential.PhaseDecay
