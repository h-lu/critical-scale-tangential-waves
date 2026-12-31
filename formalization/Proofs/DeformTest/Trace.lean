module
public import Proofs.Inertia.Homogeneous

/-! Admissibility of scalar multiples of the direction field, with the normal moment required by the form domain. -/
@[expose] public noncomputable section
namespace Tangential.DeformTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation DeformGap Inertia

variable {W Z f : Field} {t : Option ℝ} {q : Line}

structure Profile (t : Option ℝ) (q : Line) : Prop where
  smooth : ContDiff ℝ ∞ q
  square : MemLp q 2 (volume.restrict (spanZ t))
  first : MemLp (deriv q) 2 (volume.restrict (spanZ t))
  bound : ∃ C, ∀ z, |q z| ≤ C
  der : ∃ C, ∀ z, |deriv q z| ≤ C

structure Probe (t : Option ℝ) (f : Field) : Prop where
  smooth : ContDiff ℝ ∞ f
  confined : Confined (region t) (jet f)
  bound : NormalBound f
  x : NormalBound (dx f)
  y : NormalBound (dy f)

def Fast (f : Field) := Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ p, |f p| ≤ C * exp (-1 * |p.1|)

lemma Fast.bound (hf : Fast f) : NormalBound f := by
  obtain ⟨hc,C,hC,h⟩ := hf
  exact NormalBound.bounded hc fun p => (h p).trans
    (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by simp)))

lemma exp_weight : MemLp (fun s : ℝ => exp (-1 * |s|)) 2 := by
  have hm : Continuous (fun s : ℝ => exp (-1 * |s|)) := by fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have he : (fun s : ℝ => exp (-1 * |s|)^2) = fun s => exp (-2 * |s|) := by
    ext s; rw [sq,← Real.exp_add]; ring_nf
  rw [he]
  exact exp_abs_int two_pos

lemma Fast.product (hf : Fast f) (hq : Continuous q) (hi : MemLp q 2 (volume.restrict (spanZ t))) :
    L2Cell t (f * transverse q) := by
  obtain ⟨hc,C,_,h⟩ := hf
  have ht := tensor_l2 exp_weight hi
  refine ht.control (hc.mul (hq.comp continuous_snd)) (a:=C) fun p => ?_
  simp only [Pi.mul_apply,transverse,tensor,abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p) (abs_nonneg _)

lemma Fast.weighted (hf : Fast f) (hq : Continuous q) (hi : MemLp q 2 (volume.restrict (spanZ t))) :
    IntegrableOn (fun p => |p.1| * (f * transverse q) p ^ 2) (region t) := by
  obtain ⟨hc,C,hC,h⟩ := hf
  have ht := ((exp_abs_int one_pos).mul_prod hi.integrable_sq).const_mul (C^2)
  rw [IntegrableOn,measure_region]
  refine ht.mono' (show Continuous (fun p : Pt => |p.1| * (f * transverse q) p ^ 2) from
    continuous_fst.abs.mul ((hc.mul (hq.comp continuous_snd)).pow 2)).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (by positivity),Pi.mul_apply,transverse,mul_pow,← mul_assoc]
  have h1 : |p.1| * exp (-1 * |p.1|) ≤ 1 := by
    have he : |p.1| ≤ exp |p.1| := by linarith [Real.add_one_le_exp |p.1|]
    rw [neg_one_mul,Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
  calc
    _ ≤ |p.1| * (C * exp (-1 * |p.1|))^2 * q p.2^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr ((h p).trans (le_abs_self _))) (abs_nonneg _)) (sq_nonneg _)
    _ = (|p.1| * exp (-1 * |p.1|)) * (C^2 * (exp (-1 * |p.1|) * q p.2^2)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h1

lemma frame_bounds (h : UnitFrame W Z) : Fast Z ∧ Fast (dx Z) ∧ Fast (dy Z) := by
  have he (i j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ p, |mixed Z i j p| ≤ C * exp (-1 * |p.1|) := by
    obtain ⟨C,hC,hb⟩ := h.decay i j
    exact ⟨C,hC,fun p => hb _ _ trivial⟩
  refine ⟨⟨h.smooth.continuous,?_⟩,⟨(dx_smooth h.smooth).continuous,?_⟩,
    ⟨(dy_smooth h.smooth).continuous,?_⟩⟩
  · simpa only [mixed_eq,Function.iterate_zero_apply] using he 0 0
  · simpa only [mixed_eq,Function.iterate_zero_apply,Function.iterate_one] using he 1 0
  · simpa only [mixed_eq,Function.iterate_zero_apply,Function.iterate_one] using he 0 1

def test (Z : Field) (q : Line) := Z * transverse q

lemma admissible (h : UnitFrame W Z) (hq : Profile t q) : Probe t (test Z q) := by
  obtain ⟨hz,hx,hy⟩ := frame_bounds h
  have hs : ContDiff ℝ ∞ (transverse q) := hq.smooth.comp contDiff_snd
  have hd := h.smooth.differentiable (by simp)
  have hd' := hs.differentiable (by simp)
  have h1 : Continuous (deriv q) := hq.smooth.continuous_deriv (by simp)
  have hq' := hq.smooth.continuous
  have hx' : dx (test Z q) = dx Z * transverse q := by
    rw [test,dx_mul hd hd',dx_transverse,mul_zero,add_zero]
  have hy' : dy (test Z q) = dy Z * transverse q + Z * transverse (deriv q) := by
    rw [test,dy_mul hd hd',dy_transverse]
  obtain ⟨C,hC⟩ := hq.bound
  obtain ⟨B,hB⟩ := hq.der
  have ht := NormalBound.bounded (f:=transverse q) hs.continuous (fun p => hC p.2)
  have hu := NormalBound.bounded (f:=transverse (deriv q)) (h1.comp continuous_snd) (fun p => hB p.2)
  refine ⟨h.smooth.mul hs,⟨⟨hz.product hq' hq.square,?_,?_⟩,hz.weighted hq' hq.square⟩,
    hz.bound.mul ht,?_,?_⟩
  · change L2Cell t (dx (test Z q))
    rw [hx']; exact hx.product hq' hq.square
  · change L2Cell t (dy (test Z q))
    rw [hy']; exact (hy.product hq' hq.square).add (hz.product h1 hq.first)
  · rw [hx']; exact hx.bound.mul ht
  · rw [hy']; exact (hy.bound.mul ht).add (hz.bound.mul hu)

end Tangential.DeformTest

