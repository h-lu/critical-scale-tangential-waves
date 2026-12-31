module
public import Proofs.PhaseJoint.Change

/-! Invariance of the mixed rapid class under smooth changes of parameter and normal scale. -/
@[expose] public noncomputable section
namespace Tangential.PhaseJoint
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseDecay
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → Line} {p : E} {a B M : ℝ}

variable {n : ℕ} {u : Line} {v : E} {k : E → ℝ}

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {A : D → E}
  {V : Set D} {r : D → ℝ} {q : D}

variable [FiniteDimensional ℝ E] (c : Change V U A r)
include c

lemma Change.horizontal (h : Family U f) (v : D)
    (hi : ∀ {f}, Family U f → Order V n (pull A r f)) :
    Order V n (fun x => pull A r (PhaseDecay.step (fderiv ℝ A x v) f) x) := by
  let b := Module.finBasis ℝ E
  let H := fun x => fderiv ℝ A x v
  have hd (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ H x :=
    ((c.smooth x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
  let B := fun i x => (b.repr (H x)) i
  have hb (i) (x) (hx : x ∈ V) : ContDiffAt ℝ ∞ (B i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contDiffAt.comp x (hd x hx)
  refine (Order.sum c.opened (t:=Finset.univ)
    (fun i _ => (hi (h.next (b i))).scale (hb i))).congr ?_
  intro p _
  funext s
  change _ = fderiv ℝ (fun y => f y (r p*s)) (A p) (H p)
  conv_rhs => rw [← b.sum_repr (H p),map_sum]
  simp only [Finset.sum_apply,Pi.mul_apply,scalar,B,PhaseDecay.step,map_smul,smul_eq_mul,pull]

lemma Change.param (h : Family U f) : Param V (pull A r f) := by
  intro n
  induction n generalizing f with
  | zero => exact c.base h
  | succ n ih =>
    refine ⟨ih h,fun v => ?_⟩
    have hk (x) (hx : x ∈ V) :
        ContDiffAt ℝ ∞ (fun x => fderiv ℝ r x v) x :=
      ((c.scale x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
    refine ((c.horizontal h v ih).add ((ih h.d).scale hk).position).congr ?_
    intro p hp
    funext s
    rw [c.step h hp]
    simp only [Pi.add_apply,Pi.mul_apply,scalar,pull,stretchLine,id_eq,mul_assoc]

theorem Change.family (h : Family U f) : Family V (pull A r f) := by
  intro n
  induction n generalizing f with
  | zero => exact c.param h
  | succ n ih => exact up (ih h) (c.normal h) ((ih h.d).scale c.scale)

omit c in
theorem compose {V : Set D} (h : Family U f) (ho : IsOpen V)
    (ha : MapsTo A V U) (hx : ∀ x ∈ V, ContDiffAt ℝ ∞ A x) : Family V (f ∘ A) := by
  have c : Change V U A (fun _ => 1) :=
    ⟨ho,ha,hx,fun _ _ => contDiffAt_const,fun _ _ => one_pos⟩
  refine (c.family h).congr (fun p _ => ?_)
  funext s
  simp [pull]

end Tangential.PhaseJoint
