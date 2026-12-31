module
public import Proofs.Turns.Count

/-! Orientation of a simple crossing for the pair consisting of a function and its scaled derivative. -/
@[expose] public noncomputable section
namespace Tangential.Turns
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation

variable {L h a b t x y : ℝ} {X Y : ℝ → Pt} {f g : Line} {k : ℤ}


def data (h : ℝ) (f : Line) : ℝ → Pt := fun t => (f t,h*deriv f t)

lemma simple (hx : data h f x ≠ 0) (he : f x = 0) : deriv f x ≠ 0 := by
  intro hd
  exact hx (by simp [data,he,hd])

lemma secant (hh : 0 < h) (hf : Differentiable ℝ f)
    (hx : data h f x ≠ 0) (he : f x = 0) :
    ∀ᶠ y in 𝓝[≠] x, 0 < (y-x)*(f y*(h*deriv f x)) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp (hf x).hasDerivAt).mul_const (h*deriv f x)
  have hs : 0 < deriv f x * (h*deriv f x) := by
    rw [mul_left_comm,← sq]
    exact mul_pos hh (sq_pos_of_ne_zero (simple hx he))
  filter_upwards [ht.eventually (lt_mem_nhds hs),self_mem_nhdsWithin] with y hy hn
  change y ≠ x at hn
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hy
  rw [slope_def_field,he,sub_zero] at hp
  convert hp using 1
  field_simp [sub_ne_zero.mpr hn]

lemma sine {s t : ℝ} (hb : t ∈ Ioo (-π) π) (hp : 0 < s * sin t) : 0 < s * (t/π) := by
  rw [← mul_div_assoc]
  refine div_pos ?_ pi_pos
  rcases mul_pos_iff.mp hp with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact mul_pos hs (by
      by_contra! h
      exact ht.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h hb.1.le))
  exact mul_pos_of_neg_of_neg hs (by
    by_contra! h
    exact ht.not_ge (sin_nonneg_of_nonneg_of_le_pi h hb.2.le))

variable {u : ℝ → ℂ}

def phase (u : ℝ → ℂ) : Line := fun t => (u t).im / π

lemma Lift.vanish (hu : Lift (data h f) u) (x : ℝ) :
    f x = 0 ↔ sin (u x).im = 0 := by
  have he : f x = exp (u x).re * sin (u x).im :=
    (congrArg Complex.im (hu.val x)).symm.trans (Complex.exp_im _)
  rw [he,mul_eq_zero,or_iff_right (exp_pos _).ne']

lemma Lift.sine (hu : Lift (data h f) u) (he : f x = 0) (y : ℝ) :
    f y * (h*deriv f x) =
      exp (u y).re * exp (u x).re * sin ((u y).im-(u x).im) := by
  have ha : f y = exp (u y).re * sin (u y).im :=
    (congrArg Complex.im (hu.val y)).symm.trans (Complex.exp_im _)
  have hb : h*deriv f x = exp (u x).re * cos (u x).im :=
    (congrArg Complex.re (hu.val x)).symm.trans (Complex.exp_re _)
  rw [sin_sub,(hu.vanish _).mp he,ha,hb]
  ring

end Tangential.Turns
