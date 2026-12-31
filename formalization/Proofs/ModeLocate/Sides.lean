module
public import Proofs.ModeLocate.Window

/-! A distant mark fixes the sign of both increments of the monotone weight. -/
@[expose] public noncomputable section
namespace Tangential.ModeLocate
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModePeak ModeWindow ModeWeight ModeCompact ModeScale
open Wall.Blowup

variable {g : Geometry} {c : Cells} {h a b₀ ρ y s t L η : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {T : ℕ → Line} {σ : Line}
  {H M D : Steps} {Q : ℕ → Pt} {U V F : Solutions} {f W R : Field} {p : Pt}

namespace Window
variable (e : Window P H U V b T M Q ρ a f)
include e

lemma right (hn : ∀ z, ∃ᶠ n in atTop, displacement H M Q n < z) (p : Pt) :
    |dilate f ρ⁻¹ p| ≤ exp (a*p.2 + (b.a*b.B - b.a*ρ⁻¹*|p.1|)) := by
  let t := ρ⁻¹*p.2
  refine e.bound p (e.scaled p.2) ((hn (min t 0)).mono fun n hh => ?_)
  have hm := (div_lt_iff₀ (e.pos n)).mp hh
  have hx := mul_le_mul_of_nonneg_right (min_le_left t 0) (e.pos n).le
  have hy := mul_le_mul_of_nonneg_right (min_le_right t 0) (e.pos n).le
  have ht := (e.peaks.scale n).mono
  have h₁ := ht (show M n ≤ base Q n + H n*t by linarith only [hm,hx])
  have h₂ := ht (show M n ≤ base Q n by linarith only [hm,hy])
  change change H M Q T t n ≤ increment H Q T t n
  rw [change,increment,cost,cost,abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₂),sub_sub_sub_cancel_right]

lemma left (hn : ∀ z, ∃ᶠ n in atTop, z < displacement H M Q n) (p : Pt) :
    |dilate f ρ⁻¹ p| ≤ exp (-(a*p.2) + (b.a*b.B - b.a*ρ⁻¹*|p.1|)) := by
  let t := ρ⁻¹*p.2
  refine e.bound p (e.scaled p.2).neg ((hn (max t 0)).mono fun n hh => ?_)
  have hm := (lt_div_iff₀ (e.pos n)).mp hh
  have hx := mul_le_mul_of_nonneg_right (le_max_left t 0) (e.pos n).le
  have hy := mul_le_mul_of_nonneg_right (le_max_right t 0) (e.pos n).le
  have ht := (e.peaks.scale n).mono
  have h₁ := ht (show base Q n + H n*t ≤ M n by linarith only [hm,hx])
  have h₂ := ht (show base Q n ≤ M n by linarith only [hm,hy])
  change change H M Q T t n ≤ -increment H Q T t n
  rw [change,increment,cost,cost,abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  exact le_of_eq (by ring)

end Window

end Tangential.ModeLocate
