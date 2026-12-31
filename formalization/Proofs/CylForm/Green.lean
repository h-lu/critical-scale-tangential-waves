module
public import Proofs.CylForm.Divergence

/-! Green's second identity for the variable metric with one-sided control of the gradients. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

lemma divergence (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u) :
    f * d.L u - d.L f * u =
      dx (dx (M*f*u) - (dx M*f*u + (2:ℝ) • (M*f*dx u))) +
        dy (M⁻¹*dy f*u - f*(M⁻¹*dy u)) := by
  have h := hf.differentiable (by decide)
  have k := hu.differentiable (by decide)
  have m := d.smooth.diff
  have n := d.smooth_inv.diff
  have e : dx (M*f*u) - (dx M*f*u + (2:ℝ) • (M*f*dx u)) =
      M*dx f*u - f*(M*dx u) := by
    rw [dx_mul (m.mul h) k,dx_mul m h]
    funext p
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have a : Differentiable ℝ (M*dx f) := m.mul (diff_dx hf)
  have b : Differentiable ℝ (M*dx u) := m.mul (diff_dx hu)
  have s : Differentiable ℝ (M⁻¹*dy f) := n.mul (diff_dy hf)
  have t : Differentiable ℝ (M⁻¹*dy u) := n.mul (diff_dy hu)
  rw [e,dx_sub (a.mul k) (h.mul b),dy_sub (s.mul k) (h.mul t),dx_mul a k,dx_mul h b,
    dy_mul s k,dy_mul h t]
  unfold L
  ring

include d in
lemma den_l2 (hi : L2Cell (some T) f) : L2Cell (some T) (M*f) := by
  simpa only [d.den_eq] using Wall.prodL d.den hi
include d in
lemma rev_l2 (hi : L2Cell (some T) f) : L2Cell (some T) (M⁻¹*f) := by
  simpa only [d.rev_eq] using Wall.prodL d.rev hi

lemma green_zero (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (ha : Allowed (some T) f) (hb : Allowed (some T) u) (hi : L2Cell (some T) f)
    (hj : CellForm (some T) (jet u))
    (hw : IntegrableOn (f*d.L u-d.L f*u) (region (some T))) :
    (∫ p in region (some T), (f*d.L u-d.L f*u) p) = 0 := by
  rw [d.divergence hf hu] at hw ⊢
  have h : ContDiff ℝ 1 f := hf.of_le (by decide)
  have k : ContDiff ℝ 1 u := hu.of_le (by decide)
  have m : ContDiff ℝ 1 M := d.smooth.reg.of_le (by simp)
  have n : ContDiff ℝ 1 M⁻¹ := d.smooth_inv.reg.of_le (by simp)
  have e : Allowed (some T) M := ⟨d.frame.pos,d.smooth.per⟩
  have s : Allowed (some T) M⁻¹ := ⟨d.frame.pos,d.smooth_inv.per⟩
  have hz : L2Cell (some T) (dx M*f) := by
    simpa only [d.first] using Wall.prodL d.coeff.j hi
  apply boundary _ _ _ _ _ _ _ _ hw
  · exact ((d.smooth.reg.of_le (by simp)).mul hf).mul hu
  · exact (((d.smooth.first.reg.of_le (by simp)).mul h).mul k).add
      (contDiff_const.smul ((m.mul h).mul (contDiff_dx hu (by decide))))
  · exact ((n.mul (contDiff_dy hf (by decide))).mul k).sub
      (h.mul (n.mul (contDiff_dy hu (by decide))))
  · exact (e.mul ha).mul hb
  · exact ((e.dx.mul ha).mul hb).add (((e.mul ha).mul hb.dx).smul _)
  · exact ((s.mul (ha.dy (hf.differentiable (by decide)))).mul hb).sub
      (ha.mul (s.mul (hb.dy (hu.differentiable (by decide)))))
  · exact (d.den_l2 hi).integrable_mul hj.l2
  · exact (hz.integrable_mul hj.l2).add
      (((d.den_l2 hi).integrable_mul hj.pair.1.derL2).smul _)

lemma green (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (ha : Allowed (some T) f) (hb : Allowed (some T) u) (hi : L2Cell (some T) f)
    (hj : CellForm (some T) (jet u)) (he : L2Cell (some T) (d.L f))
    (hk : L2Cell (some T) (d.L u)) :
    pair (some T) f (d.L u) = pair (some T) (d.L f) u := by
  have a : IntegrableOn (f*d.L u) (region (some T)) := hi.integrable_mul hk
  have b : IntegrableOn (d.L f*u) (region (some T)) := he.integrable_mul hj.l2
  have h := d.green_zero hf hu ha hb hi hj (a.sub b)
  rw [integral_sub' a b] at h
  exact sub_eq_zero.mp h

end System

end Tangential.CylForm
