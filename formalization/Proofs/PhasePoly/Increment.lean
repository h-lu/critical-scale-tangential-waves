module
public import Proofs.PhasePoly.Fields

/-! The leading change at a specified positive power, with an exact polynomial remainder. -/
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

structure Inc (U : Set Point) (P : (Point → X) → Prop) (n : ℕ)
    (f f' : ℝ → Point → X) (a : Point → X) : Prop where
  lo : Poly U P f
  hi : Poly U P f'
  rem : ∃ e, Poly U P e ∧ EqOn (e 0) a U ∧ ∀ t, EqOn (f' t) (f t + t^n • e t) U

namespace Inc
variable [Space P] (h : Inc U P n f f' a)

lemma same (hf : Poly U P f) : Inc U P n f f 0 :=
  ⟨hf,hf,_,hf.zero,fun _ _ => rfl,by simp [EqOn]⟩

omit [Space P] in
lemma change (hf : Poly U P f) (ha : P a) (n : ℕ) :
    Inc U P n f (fun t => f t + t^n • a) a :=
  ⟨hf,hf.add ((Poly.const ha).power n),_,Poly.const ha,fun _ _ => rfl,fun _ _ _ => rfl⟩

omit [Space P] in
lemma higher (hf : Poly U P f) (ha : P a) (n : ℕ) :
    Inc U P n f (fun t => f t + t^(n+1) • a) 0 := by
  refine ⟨hf,hf.add ((Poly.const ha).power (n+1)),_,(Poly.const ha).shift,?_,?_⟩
  · simp [EqOn]
  intro t
  rw [smul_smul,pow_succ]
  exact fun _ _ => rfl

omit [Space P] in
lemma base (h : Inc U P n f f' a) (hn : 0 < n) : EqOn (f' 0) (f 0) U := by
  obtain ⟨_,_,_,he⟩ := h.rem
  simpa only [zero_pow hn.ne',zero_smul,add_zero] using he 0

include h

omit [Space P] in
lemma head (he : EqOn a b U) : Inc U P n f f' b := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  exact ⟨h.lo,h.hi,r,hr,h0.trans he,ht⟩

omit [Space P] in
lemma add (k : Inc U P n g g' b) :
    Inc U P n (fun t => f t+g t) (fun t => f' t+g' t) (a+b) := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  obtain ⟨s,hs,k0,kt⟩ := k.rem
  refine ⟨h.lo.add k.lo,h.hi.add k.hi,_,hr.add hs,
    fun p hp => congrArg₂ (·+·) (h0 hp) (k0 hp),fun t p hp => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,ht t hp,kt t hp,smul_add]
  abel

lemma sub (k : Inc U P n g g' b) :
    Inc U P n (fun t => f t-g t) (fun t => f' t-g' t) (a-b) := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  obtain ⟨s,hs,k0,kt⟩ := k.rem
  refine ⟨h.lo.sub k.lo,h.hi.sub k.hi,_,hr.sub hs,
    fun p hp => congrArg₂ (·-·) (h0 hp) (k0 hp),fun t p hp => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,ht t hp,kt t hp,smul_sub]
  abel

lemma smul (d : ℝ) : Inc U P n (fun t => d • f t) (fun t => d • f' t) (d • a) := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  refine ⟨h.lo.smul d,h.hi.smul d,_,hr.smul d,fun p hp => congrArg (d • ·) (h0 hp),
    fun t p hp => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,ht t hp,smul_add,smul_comm d]

omit [Space P] in
lemma shift : Inc U P n (fun t => t • f t) (fun t => t • f' t) 0 := by
  obtain ⟨r,hr,h0,ht⟩ := h.rem
  refine ⟨h.lo.shift,h.hi.shift,_,hr.shift,by simp [EqOn],fun t p hp => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,ht t hp,smul_add,smul_comm t]

end Inc

end Tangential.PhasePoly
