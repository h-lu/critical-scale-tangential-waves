module
public import Proofs.PhaseEven.Smooth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arbitrary smooth divisibility is stable under the singular radial derivative. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

def DivisibleAt (n : ℕ) (f : ℝ × E → ℝ) (p : E) : Prop :=
  ∃ g : ℝ × E → ℝ, ContDiffAt ℝ ∞ g (0,p) ∧
    ∀ᶠ z in 𝓝 ((0:ℝ),p), f z = z.1^n*g z

def Vanish (f : ℝ × E → ℝ) (p : E) := ∀ n : ℕ, DivisibleAt n f p

def lift (f : ℝ × E → ℝ) (z : ℝ × E) := f (√(2*z.1),z.2)
def tangent (f : ℝ × E → ℝ) (v z : ℝ × E) :=
  fderiv ℝ f z (v.1/z.1,v.2)

lemma Vanish.smooth (h : Vanish f p) : ContDiffAt ℝ ∞ f (0,p) := by
  obtain ⟨g,hg,he⟩ := h 0
  refine hg.congr_of_eventuallyEq ?_
  simpa only [pow_zero,one_mul,EventuallyEq] using he

lemma differential (h : DifferentiableAt ℝ g x) (v : ℝ × E) (n : ℕ) :
    tangent (fun z => z.1^(n+3)*g z) v x = x.1^n *
      (x.1^2 * fderiv ℝ g x (v.1,x.1 • v.2) + g x * ((n+3:ℕ) * x.1 * v.1)) := by
  have hd := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=x)).pow (n+3)).fun_mul h.hasFDerivAt
  rw [tangent,hd.fderiv]
  change x.1^(n+3)*fderiv ℝ g x (v.1/x.1,v.2) +
    g x * (((n+3:ℕ) • x.1^(n+3-1)) * (v.1/x.1)) = _
  rw [nsmul_eq_mul,show n+3-1=n+2 by omega,pow_add,pow_add]
  rcases eq_or_ne x.1 0 with he|he
  · simp [he]
  have hv : (v.1,x.1 • v.2) = x.1 • (v.1/x.1,v.2) := by
    rw [Prod.smul_mk,smul_eq_mul,mul_div_cancel₀ _ he]
  rw [hv,map_smul,smul_eq_mul]
  field_simp

lemma Vanish.tangent (h : Vanish f p) (v : ℝ × E) :
    Vanish (PhaseEven.tangent f v) p := by
  intro n
  obtain ⟨g,hg,he⟩ := h (n+3)
  refine ⟨fun z => z.1^2 * fderiv ℝ g z (v.1,z.1 • v.2) +
    g z * ((n+3:ℕ) * z.1 * v.1),?_,?_⟩
  · have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) (0,p) := hg.fderiv_right (by simp)
    fun_prop
  have hf : f =ᶠ[𝓝 (0,p)] fun z => z.1^(n+3)*g z := he
  filter_upwards [hf.fderiv (𝕜:=ℝ),(hg.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually
    (by simp)] with z hz hgz
  rw [← differential (hgz.differentiableAt one_ne_zero) v n]
  exact congrArg (fun l : ℝ × E →L[ℝ] ℝ => l (v.1/z.1,v.2)) hz

end Tangential.PhaseEven
