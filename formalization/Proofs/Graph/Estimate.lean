module
public import Proofs.Graph.Core

/-! The confining graph norm. Testing the elliptic equation with V f
controls multiplication by the unbounded potential, including its slope. -/
public noncomputable section
namespace Tangential
open Galerkin MeasureTheory StripTrace
variable {V : Line} {c : Cells} {T : ℝ} {f : Field}

lemma IsUpper.slope_one (h : IsUpper V) (s : ℝ) : |deriv V s| ≤ 1 := by
  have le (a : ℝ) : deriv V a ≤ 1 := by
    by_contra! ha
    obtain ⟨B,hB⟩ := h.matched.2.2
    have hb := (abs_nonneg _).trans (hB 0)
    let d := (B+1)/(deriv V a-1)
    have hd : 0 < d := div_pos (by linarith) (by linarith)
    have hh := h.separation (a:=a) hd le_rfl
    rw [add_sub_cancel_right] at hh
    have he : d * (deriv V a-1) = B+1 := div_mul_cancel₀ _ (by linarith)
    have ht := abs_add_le a d
    rw [abs_of_pos hd] at ht
    nlinarith only [he,hh,ht,(abs_le.mp (hB (a+d))).2,h.above a]
  exact abs_le.mpr ⟨by linarith [le (-s),h.odd s],le s⟩

namespace Core
variable (hf : Core T f) (hc : c.Lines) (ht : 0 < T)
include hf hc ht

lemma grad_bound :
    N T f ^ 2 + N T (dx f) ^ 2 + N T (dy f) ^ 2 ≤ N T (A c.upper f) ^ 2 := by
  have h := hf.strong ht hc.isUpper
  exact (hc.unit_coercive h.form).trans <| h.energy_bound.trans <|
    (mul_le_mul_of_nonneg_right (h.l2_bound hc) (massNorm_nonneg _ _)).trans_eq (sq _).symm

lemma y_bound :
    N T (dy f) ^ 2 + N T (dx (dy f)) ^ 2 + N T (dy (dy f)) ^ 2 ≤
      N T (A c.upper f) ^ 2 :=
  (hc.unit_coercive (hf.second.form ht)).trans ((hf.regular ht hc.isUpper).derivative_bound hc)

lemma weighted_bound : N T (liftLine c.upper*f) ≤ N T (A c.upper f) := by
  have hV := hc.isUpper
  have h := hf.strong ht hV
  have hw := (hf.weighted hV).form ht
  have he : 2*N T (liftLine c.upper*f)^2 ≤
      energy (some T) (liftLine c.upper) (jet (liftLine c.upper*f)) (jet f) +
        mass (some T) (f*dx f) := by
    rw [massNorm_sq,energy,mass,pair,← integral_const_mul,← integral_add
      (hw.qpair h.form hc.1.lift) (h.l2.integrable_mul h.x).abs]
    apply integral_mono ((hw.l2.integrable_mul hw.l2).const_mul _)
      ((hw.qpair h.form hc.1.lift).add (h.l2.integrable_mul h.x).abs)
    intro p
    have hD : Differentiable ℝ (liftLine c.upper) :=
      (hc.1.lift.1.differentiable (by decide))
    simp only [cross,jet,dx_mul hD hf.diff,dy_mul hD hf.diff,dx_line,dy_line,
      Pi.add_apply,Pi.mul_apply,Pi.zero_apply,liftLine]
    have he := neg_abs_le (deriv c.upper p.1 * (f p*dx f p))
    rw [abs_mul] at he
    have ha := mul_le_mul_of_nonneg_right (hV.slope_one p.1) (abs_nonneg (f p*dx f p))
    have hv := (abs_nonneg _).trans (hV.above p.1).le
    nlinarith only [he,ha,mul_nonneg hv (sq_nonneg (dx f p)),mul_nonneg hv (sq_nonneg (dy f p))]
  rw [h.weak hw] at he
  have hh := he.trans (add_le_add ((le_abs_self _).trans (pair_abs_le hw.l2 h.image))
    (mass_product h.l2 h.x))
  change 2*N T (liftLine c.upper*f)^2 ≤ N T (liftLine c.upper*f)*N T (A c.upper f) +
    N T f*N T (dx f) at hh
  apply le_of_sq_le_sq _ (massNorm_nonneg _ _)
  nlinarith only [hh,hf.grad_bound hc ht,sq_nonneg (N T (dy f)),sq_nonneg (N T f - N T (dx f)),
    sq_nonneg (N T (liftLine c.upper*f) - N T (A c.upper f))]

lemma position_bound : N T ((Prod.fst : Field)*f) ≤ N T (A c.upper f) := by
  refine le_trans ?_ (hf.weighted_bound hc ht)
  nth_rw 1 [← one_mul (N T (liftLine c.upper*f))]
  refine massNorm_mono (hf.weighted hc.isUpper).l2 hf.position.l2 zero_le_one
    (.of_forall fun p => ?_)
  simp only [Pi.mul_apply,abs_mul,liftLine,one_mul]
  exact mul_le_mul_of_nonneg_right ((hc.isUpper.above p.1).le.trans (le_abs_self _)) (abs_nonneg _)

lemma xx_bound : N T (dx (dx f)) ≤ 4 * N T (A c.upper f) := by
  have he : dx (dx f) = (2:ℝ) • (liftLine c.upper*f) - A c.upper f - dy (dy f) := by
    ext x
    simp only [A,lap,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hg := ((hf.weighted hc.isUpper).smul 2).l2
  have ho := (hf.operator hc.isUpper).l2
  have hb : N T (dy (dy f)) ≤ N T (A c.upper f) := by
    apply le_of_sq_le_sq _ (massNorm_nonneg _ _)
    exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hf.y_bound hc ht)
  rw [he]
  refine (massNorm_sub (hg.sub ho) hf.second.second.l2).trans
    ((add_le_add (massNorm_sub hg ho) hb).trans ?_)
  rw [massNorm_smul _ (hf.weighted hc.isUpper).l2,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hf.weighted_bound hc ht]
end Core
end Tangential

