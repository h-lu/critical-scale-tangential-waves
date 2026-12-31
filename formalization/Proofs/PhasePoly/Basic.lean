module
public import Proofs.PhaseLaw.Flux

/-! Finite polynomials in the small parameter, with coefficient laws required only on the open band. -/
@[expose] public noncomputable section
namespace Tangential.PhasePoly
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseOrbit PhasePath PhaseScale PhaseScalar PhaseLaw
open PhaseDecay hiding wave
open scoped RealInnerProductSpace

variable {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] {U : Set Point}
  {P : (Point → X) → Prop} {Q : (Point → Y) → Prop} {R : (Point → Z) → Prop}
  {f g : ℝ → Point → X} {p : Point}

class Space (P : (Point → X) → Prop) : Prop where
  plus : ∀ {a b}, P a → P b → P (a+b)
  times : ∀ {a}, P a → ∀ t : ℝ, P (t • a)

inductive Poly (U : Set Point) (P : (Point → X) → Prop) : (ℝ → Point → X) → Prop
  | const {a} (ha : P a) : Poly U P (fun _ => a)
  | add {f g : ℝ → Point → X} (hf : Poly U P f) (hg : Poly U P g) : Poly U P (fun t => f t + g t)
  | shift {f : ℝ → Point → X} (hf : Poly U P f) : Poly U P (fun t => t • f t)
  | congr {f g : ℝ → Point → X} (hf : Poly U P f) (hg : ∀ t, P (g t)) (he : ∀ t, EqOn (f t) (g t) U) :
      Poly U P g

namespace Poly
variable [Space P]

lemma value (hf : Poly U P f) (t : ℝ) : P (f t) := by
  induction hf with
  | const ha => exact ha
  | add _ _ ih ig => exact Space.plus ih ig
  | shift _ ih => exact Space.times ih _
  | congr _ hg _ _ => exact hg t

lemma zero (hf : Poly U P f) : Poly U P (fun _ => (0 : Point → X)) := by
  apply Poly.const
  simpa only [zero_smul] using Space.times (hf.value 0) 0

omit [Space P] in
lemma power (hf : Poly U P f) (n : ℕ) : Poly U P (fun t => t^n • f t) := by
  induction n with
  | zero => simpa only [pow_zero,one_smul] using hf
  | succ n ih => simpa only [smul_smul,← pow_succ'] using ih.shift

lemma split (hf : Poly U P f) :
    ∃ r, Poly U P r ∧ ∀ t, EqOn (f t) (f 0 + t • r t) U := by
  induction hf with
  | const ha =>
    refine ⟨_,(Poly.const ha (U:=U)).zero,fun t => ?_⟩
    simp [EqOn]
  | @add f g hf hg ih ig =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨d,hd,hl⟩ := ig
    refine ⟨_,ha.add hd,fun t p hp => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,he t hp,hl t hp,smul_add]
    abel
  | shift hf _ =>
    refine ⟨_,hf,fun _ => ?_⟩
    simp [EqOn]
  | congr hf hg he ih =>
    obtain ⟨r,hr,ht⟩ := ih
    refine ⟨r,hr,fun t p hp => ?_⟩
    simp only [Pi.add_apply,← he t hp,← he 0 hp]
    exact ht t hp

lemma divide (hf : Poly U P f) (h0 : EqOn (f 0) 0 U) :
    ∃ r, Poly U P r ∧ ∀ t, EqOn (f t) (t • r t) U := by
  obtain ⟨r,hr,he⟩ := hf.split
  refine ⟨r,hr,fun t p hp => ?_⟩
  rw [he t hp,Pi.add_apply,h0 hp,Pi.zero_apply,zero_add]

end Poly

end Tangential.PhasePoly
