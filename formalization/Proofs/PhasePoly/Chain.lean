module
public import Proofs.PhasePoly.Increment

/-! Exact first variation rules with all higher cross terms retained in the remainder. -/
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

variable {f' g' : ℝ → Point → X} {n : ℕ} {a b : Point → X}

namespace Inc
variable [Space P] (h : Inc U P n f f' a)
include h

lemma map {T : (Point → X) → Point → Y} (hT : Linear U P Q T) :
    Inc U Q n (fun t => T (f t)) (fun t => T (f' t)) (T a) := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  refine ⟨h.lo.map hT,h.hi.map hT,_,hr.map hT,hT.eq h0,fun t p hp => ?_⟩
  rw [hT.eq (ht t) hp,hT.add (h.lo.value t) (Space.times (hr.value t) (t^n)) hp,
    Pi.add_apply,hT.smul (hr.value t) _ hp]
  rfl

lemma bilinear [Space Q] {B : (Point → X) → (Point → Y) → Point → Z}
    {w w' : ℝ → Point → Y} {d : Point → Y} (hw : Inc U Q n w w' d)
    (hn : 0 < n)
    (hl : ∀ v, Q v → Linear U P R (fun u => B u v))
    (hr : ∀ u, P u → Linear U Q R (B u)) :
    Inc U R n (fun t => B (f t) (w t)) (fun t => B (f' t) (w' t))
      (B a (w 0) + B (f 0) d) := by
  obtain ⟨r,hR,h0,ht⟩ := h.rem
  obtain ⟨s,hs,k0,kt⟩ := hw.rem
  refine ⟨h.lo.bilinear hw.lo hl hr,h.hi.bilinear hw.hi hl hr,_,
    (hR.bilinear hw.hi hl hr).add (h.lo.bilinear hs hl hr),fun p hp => ?_,fun t p hp => ?_⟩
  · have he := (hr _ (hR.value 0)).eq (hw.base hn) hp
    rw [Pi.add_apply,he,(hl _ (hw.lo.value 0)).eq h0 hp,(hr _ (h.lo.value 0)).eq k0 hp]
    rfl
  have hl' := hl _ (hw.hi.value t)
  have hr' := hr _ (h.lo.value t)
  rw [hl'.eq (ht t) hp,hl'.add (h.lo.value t) (Space.times (hR.value t) _) hp,Pi.add_apply,
    hl'.smul (hR.value t) _ hp,hr'.eq (kt t) hp,
    hr'.add (hw.lo.value t) (Space.times (hs.value t) _) hp,Pi.add_apply,
    hr'.smul (hs.value t) _ hp]
  simp only [Pi.add_apply,Pi.smul_apply,smul_add]
  abel

end Inc

end Tangential.PhasePoly
