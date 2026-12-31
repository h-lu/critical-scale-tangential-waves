module
public import Proofs.PhasePoly.Basic

/-! Linear and bilinear operations on finite families over an open band. -/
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

structure Linear (U : Set Point) (P : (Point → X) → Prop) (Q : (Point → Y) → Prop)
    (T : (Point → X) → (Point → Y)) : Prop where
  good : ∀ {u}, P u → Q (T u)
  add : ∀ {u v}, P u → P v → EqOn (T (u+v)) (T u + T v) U
  smul : ∀ {u}, P u → ∀ t : ℝ, EqOn (T (t • u)) (t • T u) U
  eq : ∀ {u v}, EqOn u v U → EqOn (T u) (T v) U

namespace Poly
variable [Space P]

lemma map {T : (Point → X) → Point → Y} (hf : Poly U P f)
    (h : Linear U P Q T) : Poly U Q (fun t => T (f t)) := by
  induction hf with
  | const ha => exact Poly.const (h.good ha)
  | add hf hg ih ig =>
    exact (ih.add ig).congr (fun t => h.good (Space.plus (hf.value t) (hg.value t)))
      (fun t => (h.add (hf.value t) (hg.value t)).symm)
  | shift hf ih =>
    exact ih.shift.congr (fun t => h.good (Space.times (hf.value t) t))
      (fun t => (h.smul (hf.value t) t).symm)
  | congr _ hg he ih => exact ih.congr (fun t => h.good (hg t)) (fun t => h.eq (he t))

lemma bilinear [Space Q] {B : (Point → X) → (Point → Y) → Point → Z} {w : ℝ → Point → Y}
    (hf : Poly U P f) (hw : Poly U Q w)
    (hl : ∀ v, Q v → Linear U P R (fun u => B u v))
    (hr : ∀ u, P u → Linear U Q R (B u)) :
    Poly U R (fun t => B (f t) (w t)) := by
  have ht := fun t => hl _ (hw.value t)
  induction hf with
  | const ha => exact hw.map (hr _ ha)
  | add hf hg ih ig =>
    exact (ih.add ig).congr (fun t => (ht t).good (Space.plus (hf.value t) (hg.value t)))
      (fun t => ((ht t).add (hf.value t) (hg.value t)).symm)
  | shift hf ih =>
    exact ih.shift.congr (fun t => (ht t).good (Space.times (hf.value t) t))
      (fun t => ((ht t).smul (hf.value t) t).symm)
  | congr _ hg he ih => exact ih.congr (fun t => (ht t).good (hg t)) (fun t => (ht t).eq (he t))

lemma smul (hf : Poly U P f) (a : ℝ) : Poly U P (fun t => a • f t) := by
  refine hf.map ⟨fun {_} hu => Space.times hu a,fun _ _ _ hp => ?_,fun _ t _ hp => ?_,
    fun he _ hp => ?_⟩
  · rw [smul_add]
  · rw [smul_comm]
  simp only [Pi.smul_apply,he hp]

lemma neg (hf : Poly U P f) : Poly U P (fun t => -f t) := by
  simpa only [neg_one_smul] using hf.smul (-1)

lemma sub (hf : Poly U P f) (hg : Poly U P g) : Poly U P (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Poly

end Tangential.PhasePoly
