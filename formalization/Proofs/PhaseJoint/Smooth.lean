module
public import Proofs.PhaseJoint.First

/-! Closure of the fast class under joint directional derivatives and smoothness on the product domain. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable [FiniteDimensional ℝ E]

def dir (w : E × ℝ) (f : E → Line) := step w.1 f + w.2 • dn f

lemma stable (h : Family U f) (w : E × ℝ) : Family U (dir w f) :=
  fun n => (h.next w.1 n).add ((h.d n).const_mul _)

omit [FiniteDimensional ℝ E] in
lemma direction (h : Family U f) {z : E × ℝ} (hz : z.1 ∈ U) (w : E × ℝ) :
    fderiv ℝ (Function.uncurry f) z w = Function.uncurry (dir w f) z := by
  rw [(joint h hz).fderiv,total_apply]
  rfl

theorem smooth (h : Family U f) :
    ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ univ) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing f with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact h.param.base.joint
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (h.opened.prod isOpen_univ),
      contDiffOn_clm_apply]
    exact ⟨fun z hz => (joint h hz.1).differentiableAt.differentiableWithinAt,
      by simp,fun w => (ih (stable h w)).congr fun z hz => direction h hz.1 w⟩

theorem smoothAt (h : Family U f) (hp : p ∈ U) (s : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (p,s) :=
  (smooth h).contDiffAt ((h.opened.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩)

end Tangential.PhaseJoint
