module
public import Proofs.TubeLap.Formula

/-! Action on the product of a line function and a normal profile. -/
@[expose] public noncomputable section
namespace Tangential.TubeLap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure

variable {g : Geometry} {h y s : ℝ} {F f : Field} {p : Pt}

variable {q : Line}

lemma x_product (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) :
    dx (liftLine q * f) = liftLine (deriv q) * f + liftLine q * dx f := by
  have hh : ContDiff ℝ ∞ (liftLine q) := hq.comp contDiff_fst
  rw [dx_mul (hh.differentiable (by simp)) (hf.differentiable (by simp)),dx_line]

lemma y_product (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) :
    dy (liftLine q * f) = liftLine q * dy f := by
  have hh : ContDiff ℝ ∞ (liftLine q) := hq.comp contDiff_fst
  rw [dy_mul (hh.differentiable (by simp)) (hf.differentiable (by simp)),dy_line,zero_mul,zero_add]

lemma x2_product (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (p : Pt) :
    dx (dx (liftLine q * f)) p =
      deriv (deriv q) p.1 * f p + 2 * deriv q p.1 * dx f p + q p.1 * dx (dx f) p := by
  have hd := (contDiff_infty_iff_deriv.mp hq).2
  have ha : ContDiff ℝ ∞ (liftLine (deriv q) * f) := (hd.comp contDiff_fst).mul hf
  have hb : ContDiff ℝ ∞ (liftLine q * dx f) := (hq.comp contDiff_fst).mul (dx_smooth hf)
  rw [x_product hq hf,dx_add (ha.differentiable (by simp)) (hb.differentiable (by simp)),
    x_product hd hf,x_product hq (dx_smooth hf)]
  simp only [Pi.add_apply,Pi.mul_apply,liftLine]
  ring

lemma product (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (g : Geometry)
    (h : ℝ) (V : Field) (p : Pt) :
    D g h V (liftLine q * f) p =
      -(h^2) * deriv (deriv q) p.1 * f p + h * deriv q p.1 * B g h f p +
      q p.1 * D g h V f p := by
  rw [D,B,D,x2_product hq hf,x_product hq hf,y_product hq hf,y_product hq (dy_smooth hf)]
  simp only [Pi.mul_apply,Pi.add_apply,liftLine]
  ring

lemma slope (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (g : Geometry)
    (h : ℝ) (p : Pt) :
    B g h (liftLine q * f) p =
      q p.1 * B g h f p - 2 * h * deriv q p.1 * f p := by
  rw [B,B,x_product hq hf]
  simp only [Pi.mul_apply,Pi.add_apply,liftLine]
  ring

end Tangential.TubeLap
