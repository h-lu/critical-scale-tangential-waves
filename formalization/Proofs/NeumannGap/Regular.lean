module
public import Proofs.NeumannGap.Euler
public import Proofs.NeumannGap.Shift

/-! Regularity, integrability and algebra of classical representatives. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

structure Regular (f : Line) : Prop where
  smooth : ContDiff ℝ 2 f
  even : ∀ s, f (-s) = f s
  size : Rank.Weighted (f,deriv f)

variable {A : LineForm.Weight} {d c : ℝ} {U f g : Line} {u : graph A}

lemma regular_rep (hs : Shift U A d) (hu : u ∈ pairs A) (hr : ContDiff ℝ 2 (rep u))
    (hd : ⇑(D A u) =ᵐ[volume] deriv (rep u)) : Regular (rep u) := by
  have hj := (Lp.memLp _).ae_eq (rep_ae u)
  have hm : ⇑(M A u) =ᵐ[volume] fun s => A s * rep u s :=
    (weight_ae u).trans (EventuallyEq.rfl.mul (rep_ae u))
  have hi := (Lp.memLp _).ae_eq hm
  refine ⟨hr,rep_even hu,⟨hj,(Lp.memLp _).ae_eq hd,?_⟩⟩
  apply (hi.integrable_sq.const_mul 4).mono'
    (continuous_abs.aestronglyMeasurable.mul hj.integrable_sq.aestronglyMeasurable)
  refine Eventually.of_forall fun s => ?_
  change ‖|s| * rep u s^2‖ ≤ 4 * (A s * rep u s)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hs.lower s) (sq_nonneg _)).trans_eq (by ring)

lemma moment_sub {x y : LineJet} (hx : Rank.Weighted x) (hy : Rank.Weighted y) (c : ℝ) :
    Integrable (fun s => |s| * (x.1 s - c*y.1 s)^2) := by
  have hi : MemLp (fun s => x.1 s - c*y.1 s) 2 := hx.mass.sub (hy.mass.const_mul c)
  apply ((hx.moment.const_mul 2).add (hy.moment.const_mul (2*c^2))).mono'
    (continuous_abs.aestronglyMeasurable.mul hi.integrable_sq.aestronglyMeasurable)
  refine Eventually.of_forall fun s => ?_
  change ‖|s| * (x.1 s - c * y.1 s)^2‖ ≤ 2 * (|s| * x.1 s ^ 2) + 2*c^2 * (|s| * y.1 s ^ 2)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have ha : (x.1 s - c*y.1 s)^2 ≤ 2*x.1 s^2 + 2*c^2*y.1 s^2 := by
    nlinarith only [sq_nonneg (x.1 s+c*y.1 s)]
  exact (mul_le_mul_of_nonneg_left ha (abs_nonneg s)).trans_eq (by ring)

namespace Regular
variable (h : Regular f)
include h

lemma diff : Differentiable ℝ f := h.smooth.differentiable (by decide)
lemma d2 : Differentiable ℝ (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) f from h.smooth)).2.2.differentiable
    (by norm_num)
lemma d0 : deriv f 0 = 0 := by
  have hg := deriv_comp_neg f 0
  simp only [show (fun x => f (-x)) = f from funext h.even,neg_zero] at hg
  linarith
lemma neg : Regular (-f) := by
  refine ⟨h.smooth.neg,by simp [h.even],?_⟩
  rw [show deriv (-f) = -deriv f from funext fun t => (h.diff t).hasDerivAt.neg.deriv]
  exact ⟨h.size.mass.neg,h.size.der.neg,by simpa using h.size.moment⟩

lemma subtract (hg : Regular g) (c : ℝ) : Regular (fun s => f s - c*g s) := by
  have hd : deriv (fun s => f s - c*g s) = fun s => deriv f s - c * deriv g s :=
    funext fun s => ((h.diff s).hasDerivAt.sub ((hg.diff s).hasDerivAt.const_mul c)).deriv
  refine ⟨h.smooth.sub (contDiff_const.mul hg.smooth),by simp [h.even,hg.even],?_⟩
  rw [hd]
  exact ⟨h.size.mass.sub (hg.size.mass.const_mul _),
    h.size.der.sub (hg.size.der.const_mul _),moment_sub h.size hg.size _⟩

end Regular

end Tangential.NeumannGap

