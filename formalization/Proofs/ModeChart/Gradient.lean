module
public import Proofs.ModeChart.Cartesian

/-! Cartesian derivative bounds at every point of the inner collar, retaining the normal tails. -/
@[expose] public noncomputable section
namespace Tangential.ModeChart
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ModeBounds ModePeak Wall
open _root_.Tangential.Geometry

variable {g : Geometry} {h a c C L D δ M K t s y S : ℝ} {p q x : Pt} {f V : Field}

variable {b : Bounds L} {A : ℝ}

variable (P : Layer.Patch g)

lemma gradient_le {F : Field} (hf : Differentiable ℝ F)
    (h₁ : |h * dx F x| ≤ M) (h₂ : |h * dy F x| ≤ M)
    (hp : mag p = 1) : |h * fderiv ℝ F x p| ≤ 2*M := by
  have hx := (fst_le_mag p).trans_eq hp
  have hy := (snd_le_mag p).trans_eq hp
  rw [gradient_apply (hf x),dot2,grad,mul_add,← mul_assoc,← mul_assoc,two_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul (_ * _) _,abs_mul (h * _) _]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans h₁)
    ((mul_le_of_le_one_right (abs_nonneg _) hy).trans h₂)

def price {L : ℝ} (b : Bounds L) (D A s : ℝ) :=
  (3+expense b D s)*amplitude b D A s

lemma Sample.gradient (v : Sample g h V f b y S) (hD : 0 < D) (hn : Near g h D 1)
    (hp : |h*p.2| ≤ g.r₀/4) (ht : |p.1-y| ≤ h*A) {u : Pt} (hu : mag u = 1) :
    |h * fderiv ℝ (localized P S f) (chart g h p) u| ≤ 2*price b D A p.2 := by
  have hs := c2 (v.smooth P)
  have h₁ := hs.differentiable (by simp)
  let z := chart g h p
  have hb (w : Pt) (hw : dist w 0 ≤ 1) : dist (Blowup.move z h w) z ≤ h*1 := by
    rw [dist_zero_right] at hw
    rw [Blowup.move,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos v.reg.step.pos]
    exact mul_le_mul_of_nonneg_left hw v.reg.step.pos.le
  have he := ModeCompact.derivative_bound (p:=0) (Blowup.lens_smooth hs z h)
    (show 0 < amplitude b D A p.2 from exp_pos _) (expense_pos b hD p.2).le
    (fun w hw => by
      rw [Blowup.lens_lap hs]
      exact v.ball P hn hp ht (hb w hw))
  rw [Blowup.lens_x h₁,Blowup.lens_y h₁] at he
  simp only [Blowup.lens,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Blowup.move,
    smul_zero,add_zero] at he
  exact gradient_le h₁ he.1 he.2 hu

end Tangential.ModeChart
