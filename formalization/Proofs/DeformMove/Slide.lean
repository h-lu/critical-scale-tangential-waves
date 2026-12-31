module
public import Proofs.DeformMove.Zoom

/-! The squared modulus, including normal weights, transfers confinement under an arbitrary change of the period origin. -/
@[expose] public noncomputable section
namespace Tangential.DeformMove
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open WholeGap DeformGap Deformation
open Floquet

variable {T β : ℝ} {f g : Field} {v : CJet} {u : CField}

def cSlide (a : ℝ) : CJet ≃ₗ[ℂ] CJet where
  toFun v := (v.1 ∘ move a,v.2.1 ∘ move a,v.2.2 ∘ move a)
  invFun v := (v.1 ∘ move (-a),v.2.1 ∘ move (-a),v.2.2 ∘ move (-a))
  left_inv v := by ext <;> simp [move]
  right_inv v := by ext <;> simp [move]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma slide_twisted (h : Twisted T β u) (a : ℝ) : Twisted T β (u ∘ move a) := by
  intro s z
  simp only [Function.comp_apply,move,add_right_comm z T a,h _ _]

lemma two_squares (ht : 0 < T) (hp : Period (fun p => f p ^ 2 + g p ^ 2) T)
    (hf : L2Cell (some T) f) (hg : L2Cell (some T) g) (a : ℝ)
    (hf' : AEStronglyMeasurable (shift f a) volume)
    (hg' : AEStronglyMeasurable (shift g a) volume) :
    L2Cell (some T) (shift f a) ∧ L2Cell (some T) (shift g a) := by
  have hi : IntegrableOn (fun p => shift f a p ^ 2 + shift g a p ^ 2) (slab T) :=
    (hp.shift_int ht (hf.integrable_sq.add hg.integrable_sq) a).1
  constructor
  · apply (memLp_two_iff_integrable_sq hf'.restrict).mpr
    refine hi.mono' (hf'.restrict.pow 2) (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (memLp_two_iff_integrable_sq hg'.restrict).mpr
    refine hi.mono' (hg'.restrict.pow 2) (Eventually.of_forall (fun p => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma squares (h : Twisted T β u) :
    Period (fun p => (u p).re ^ 2 + (u p).im ^ 2) T := by
  simp only [sq]
  exact dot_period h h

lemma slide_domain (h : TwistDomain T β v) (a : ℝ) : TwistDomain T β (cSlide a v) := by
  have hr := h.real.1.rotate a
  have hi := h.imag.1.rotate a
  have hm {f : Field} (h : LocallyIntegrableOn f univ) :=
    (locallyIntegrableOn_univ.mp h).aestronglyMeasurable
  have hx := two_squares h.1 (squares h.2.2.1) h.real.2.1.2.1 h.imag.2.1.2.1 a
    (hm hr.2.1) (hm hi.2.1)
  have hy := two_squares h.1 (squares h.2.2.2.1) h.real.2.1.2.2 h.imag.2.1.2.2 a
    (hm hr.2.2.1) (hm hi.2.2.1)
  have hu := two_squares h.1 (squares h.2.1) h.real.2.1.1 h.imag.2.1.1 a (hm hr.1) (hm hi.1)
  have hn : Period (fun p => (normalWeight * (reJet v).1) p ^ 2 +
      (normalWeight * (imJet v).1) p ^ 2) T := by
    simp only [Pi.mul_apply,mul_pow,← mul_add]
    exact (show Period (fun p => normalWeight p ^ 2) T from rfl).mul (squares h.2.1)
  have hw := (show Continuous normalWeight by unfold normalWeight; fun_prop).aestronglyMeasurable
    (μ:=volume)
  have ht := two_squares h.1 hn (confined_iff.mp h.real.2).2 (confined_iff.mp h.imag.2).2 a
    (hw.mul (hm hr.1)) (hw.mul (hm hi.1))
  exact ⟨h.1,slide_twisted h.2.1 a,slide_twisted h.2.2.1 a,slide_twisted h.2.2.2.1 a,hr,hi,
    confined_iff.mpr ⟨⟨hu.1,hx.1,hy.1⟩,ht.1⟩,confined_iff.mpr ⟨⟨hu.2,hx.2,hy.2⟩,ht.2⟩⟩

lemma slide_iff (a : ℝ) : TwistDomain T β (cSlide a v) ↔ TwistDomain T β v := by
  refine ⟨fun h => ?_,fun h => slide_domain h _⟩
  have hh : TwistDomain T β ((cSlide a).symm (cSlide a v)) := slide_domain h (-a)
  rwa [LinearEquiv.symm_apply_apply] at hh

end Tangential.DeformMove

