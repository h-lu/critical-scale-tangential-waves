module
public import Proofs.PhasePoly.Residual

/-! Vanishing order on the band and the recursive step after the leading error is cancelled. -/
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

structure Error (U : Set Point) (P : (Point → X) → Prop) (n : ℕ)
    (f : ℝ → Point → X) (a : Point → X) (g : ℝ → Point → X) : Prop where
  poly : Poly U P g
  eqn : ∀ t, EqOn (f t) (a + t^n • g t) U

namespace Error

lemma zero_eq (h : Error U P n f 0 g) (t : ℝ) : EqOn (f t) (t^n • g t) U := by
  simpa only [zero_add] using h.eqn t

variable [Space P]

lemma start (hf : Poly U P f) (ha : P a) (he : EqOn (f 0) a U) :
    ∃ r, Error U P 1 f a r := by
  obtain ⟨r,hr,ht⟩ := (hf.sub (Poly.const ha)).divide
    (fun p hp => sub_eq_zero.mpr (he hp))
  refine ⟨r,hr,fun t p hp => ?_⟩
  rw [Pi.add_apply,pow_one,add_comm]
  exact eq_add_of_sub_eq (ht t hp)

lemma next (h : Error U P n f a g) (hi : Inc U P n f f' b)
    (he : EqOn (g 0 + b) 0 U) : ∃ r, Error U P (n+1) f' a r := by
  obtain ⟨w,hw,hb,ht⟩ := hi.rem
  have hx : EqOn (g 0 + w 0) 0 U := by
    intro p hp
    rw [Pi.add_apply,hb hp]
    exact he hp
  obtain ⟨r,hr,hl⟩ := (h.poly.add hw).divide hx
  refine ⟨r,hr,fun t p hp => ?_⟩
  have hz := hl t hp
  rw [Pi.add_apply,Pi.smul_apply] at hz
  simp only [ht t hp,h.eqn t hp,Pi.add_apply,Pi.smul_apply]
  rw [add_assoc,← smul_add,hz,smul_smul,pow_succ]

end Error

lemma Poly.line_continuous {g : Geometry} {c : Cells} {W : ℝ → Data}
    (hw : Profiles g c W) (hp : p ∈ band g c) (s : ℝ) : Continuous (fun t => W t p s) := by
  induction hw with
  | const _ => exact continuous_const
  | add _ _ ih ig => exact ih.add ig
  | shift _ ih => exact continuous_id'.mul ih
  | congr _ _ he ih => exact ih.congr (fun t => congrFun (he t hp) s)

lemma remove {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t : ℝ, t^n*f t = 0) : f 0 = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (mul_eq_zero.mp (h t)).resolve_left (pow_ne_zero _ ht.ne')

end Tangential.PhasePoly
