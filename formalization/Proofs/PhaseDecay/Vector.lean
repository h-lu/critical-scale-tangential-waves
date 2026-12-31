module
public import Proofs.PhaseDecay.Depth

/-! Smooth vector fields on parameter space act at each fixed normal depth. -/
@[expose] public noncomputable section
namespace Tangential.PhaseDecay
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin PhaseGraph PhaseDisk
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

def vary (V : E → E) (f : E → Line) : E → Line := fun p => step (V p) f p

variable {V : E → E}

lemma Stage.vary [FiniteDimensional ℝ E] (h : Depth U n f) (hv : ∀ p ∈ U, ContDiffAt ℝ ∞ V p) :
    Depth U n (PhaseDecay.vary V f) := by
  let b := Module.finBasis ℝ E
  let A := fun i p => (b.repr (V p)) i
  have ha (i) (p) (hp : p ∈ U) : ContDiffAt ℝ ∞ (A i) p :=
    (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contDiffAt.comp p (hv p hp)
  refine (depth_sum h.base.opened (t:=Finset.univ)
    (fun i _ => (h.next (b i)).scale (ha i))).congr ?_
  intro p hp
  funext s
  change _ = fderiv ℝ (fun y => f y s) p (V p)
  conv_rhs => rw [← b.sum_repr (V p),map_sum]
  simp only [Finset.sum_apply,Pi.mul_apply,scalar,A,step,map_smul,smul_eq_mul]

lemma normal_power {u : Line} (ho : IsOpen U)
    (h : Rates.Higher Rates.Growth n (fun _ : Unit => liftLine u)) :
    Power U n (stretchLine u) := by
  induction n generalizing u with
  | zero =>
    exact normal ho ((h.base.1 ()).continuous.comp (continuous_id.prodMk
      (continuous_const (y:=(0:ℝ))))) h.base.2
  | succ n ih =>
    refine ⟨ih h.1,?_,ih (u:=deriv u) h.2.1⟩
    have hd : Differentiable ℝ u :=
      (h.diff ()).comp (differentiable_id.prodMk (differentiable_const (c:=(0:ℝ))))
    exact fun _ _ s => (hd s).hasDerivAt

lemma upper_power {u : Line} (ho : IsOpen U) (hu : IsUpper u) (n : ℕ) :
    Power U n (stretchLine u) :=
  normal_power ho (Rates.upper Unit hu n)

lemma position_power (ho : IsOpen U) (n : ℕ) :
    Power U n (stretchLine id) :=
  normal_power ho (Rates.higher_x Unit n)

namespace Family

lemma param (h : Family U f) : Param U f := h 0
lemma opened (h : Family U f) : IsOpen U := h.param.opened
lemma normal (h : Family U f) : Normal U f (dn f) := (h 1).der
lemma d (h : Family U f) : Family U (dn f) := fun n => (h (n+1)).d
lemma next [FiniteDimensional ℝ E] (h : Family U f) (v : E) : Family U (step v f) := fun n => (h n).next v
lemma field [FiniteDimensional ℝ E] (h : Family U f) (hv : ∀ p ∈ U, ContDiffAt ℝ ∞ V p) :
    Family U (vary V f) := fun n => (h n).vary hv

end Family

end Tangential.PhaseDecay
