module
public import Proofs.Trace.Transform
public import Waves.Normal

/-! Differentiating the original elliptic equation and constructing the
normal comparison field. The added linear term gives a strictly positive
lower slope even where the deficit is very small. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {V : Line} {W : Field}

lemma neg_deriv_even {w : Line} (hd : Differentiable ℝ w) (he : ∀ s, w (-s) = w s)
    (s : ℝ) : deriv w (-s) = -deriv w s := by
  have h := (hd (-s)).hasDerivAt.comp s (hasDerivAt_id' s).neg
  rw [show w ∘ (fun x => -x) = w from funext he] at h
  linarith [h.deriv]

lemma IsUpper.odd (hV : IsUpper V) (s : ℝ) : deriv V (-s) = -deriv V s :=
  neg_deriv_even (hV.matched.1.differentiable (by decide)) hV.even s

lemma PositiveCell.odd (hw : PositiveCell V W) (hV : IsUpper V) (s z : ℝ) :
    dx W (-s,z) = -dx W (s,z) :=
  neg_deriv_even (w := fun t => W (t,z))
    (fun t => (slice_x (hw.1.1.differentiable (by decide)) (t,z)).differentiableAt)
    (fun t => (hw.normal hV).2.1 _ _) s

lemma PositiveCell.dx_zero (hw : PositiveCell V W) (hV : IsUpper V) (z : ℝ) : dx W (0,z) = 0 := by
  have h := hw.odd hV 0 z
  rw [neg_zero] at h
  linarith

lemma IsUpper.curvature (hV : IsUpper V) (s : ℝ) : 0 < deriv (deriv V) s := by
  have h := hV.above s
  nlinarith [hV.matched.2.1 s,sq_abs s,pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0)]

lemma IsUpper.lower_slope (hV : IsUpper V) {R : ℝ} (hr : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc 0 R, d*s ≤ deriv V s := by
  have hc : ContDiff ℝ 1 (deriv V) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) V from hV.matched.1)).2.2
  obtain ⟨a,ha,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr.le)
    (hc.continuous_deriv le_rfl).continuousOn
  have hz : deriv V 0 = 0 := by
    have h0 := hV.odd 0
    rw [neg_zero] at h0
    linarith
  refine ⟨_,hV.curvature a,fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with h0|h0
  · rw [← h0,hz,mul_zero]
  obtain ⟨t,ht,he⟩ := mv_step (u := deriv V) (v := deriv (deriv V))
    (fun x _ => (hc.differentiable one_ne_zero x).hasDerivAt) h0
  have hh := h (a := t) ⟨ht.1.le,ht.2.le.trans hs.2⟩
  rw [hz,sub_zero,sub_zero] at he
  linarith [mul_le_mul_of_nonneg_right hh h0.le]

lemma PositiveCell.lap_dx_eq (hw : PositiveCell V W) (hV : IsUpper V) (x : Pt) :
    lap (dx W) x = 2*deriv V x.1*W x + 2*(V x.1-W x)*dx W x := by
  have he : lap W = (2:ℝ) • (liftLine V * W) - W*W := by
    funext y
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]
    linarith [hw.1.2 y]
  have hd := hw.1.1.differentiable (by decide)
  have hv := (contDiff_line hV.matched.1).differentiable (by decide)
  have hh : Differentiable ℝ ((2:ℝ) • (liftLine V * W)) := (hv.mul hd).const_smul (2:ℝ)
  rw [lap_dx (hw.smooth hV),he,dx_sub hh (hd.mul hd),dx_smul,dx_mul hv hd,dx_mul hd hd,dx_line]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,liftLine]; ring

namespace Trace
def linear (d : ℝ) : Field := liftLine (fun s => d*s)
def comparison (d : ℝ) (W : Field) : Field := linear d - dx W

lemma reg_linear (d : ℝ) : ContDiff ℝ ∞ (linear d) := contDiff_line (by fun_prop)
lemma dx_linear (d : ℝ) : dx (linear d) = fun _ => d := by
  ext x; simp [linear,liftLine]
lemma dy_linear (d : ℝ) : dy (linear d) = 0 := dy_line _
lemma lap_linear (d : ℝ) : lap (linear d) = 0 := by
  ext x; simp [lap,dx_linear,dy_linear,dx]

variable (hw : PositiveCell V W) (hV : IsUpper V)
include hw hV

lemma odd (d s z : ℝ) : comparison d W (-s,z) = -comparison d W (s,z) := by
  simp only [comparison,linear,liftLine,Pi.sub_apply,hw.odd hV]
  ring

lemma source (d : ℝ) (x : Pt) :
    -lap (comparison d W) x + 2*(liftLine V-W) x * comparison d W x =
      2*deriv V x.1*W x + 2*(V x.1-W x)*(d*x.1) := by
  rw [comparison,lap_sub (c2 (reg_linear d)).contDiffAt
    (c2 (dx_smooth (hw.smooth hV))).contDiffAt,lap_linear,hw.lap_dx_eq hV]
  simp only [linear,liftLine,Pi.sub_apply,Pi.zero_apply]; ring

end Trace
end Tangential

