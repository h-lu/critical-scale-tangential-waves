module
public import Proofs.ConverseFull

/-! Two exact differential identities for the metric-weighted stress and normal dilation. -/
@[expose] public noncomputable section
namespace Tangential.SelectStress
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Tangential.Geometry CapField

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {u v f M V : Field} {i j : ℕ} {C B β R : ℝ}

def pot (V u : Field) : Field := fun x =>
  (dy u x)^2/2 + V x * (u x)^2 - (u x)^3/3

def density (M V u : Field) : Field := fun x =>
  pot V u x - (momentum M u x)^2/2

def flux (M u : Field) : Field := dx u * (M * dy u)

def dilate (u : Field) : Field := fun x => 2*u x + x.2*dy u x

def moment (M u : Field) : Field := momentum M u * dilate u

def current (M V u : Field) : Field := fun x =>
  -(M x * dy u x * dilate u x) + x.2 *
    (M x * (pot V u x + (momentum M u x)^2/2))

lemma balance (hm : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, M x ≠ 0) (x : Pt) :
    dx (M * density M V u) x =
    dx M x * density M V u x + M x * dx V x * u x^2 +
    dx u x * force M V u x + dy (flux M u) x := by
  have hm' := hm.differentiable (by simp)
  have hu' := hu.differentiable (by simp)
  have hx := slice_x hu' x
  have hy := slice_x (diff_dy (c2 hu)) x
  have hw := slice_x (hv.differentiable (by simp)) x
  have hreg : ContDiff ℝ ∞ (momentum M u) := (dx_smooth hu).div hm hp
  have hs := slice_x (hreg.differentiable (by simp)) x
  have hd := (slice_x hm' x).mul (((((hy.pow 2).div_const 2).add
    (hw.mul (hx.pow 2))).sub ((hx.pow 3).div_const 3)).sub ((hs.pow 2).div_const 2))
  have he : dx u x = M x * momentum M u x := by
    simp only [momentum,Pi.div_apply,mul_div_cancel₀ _ (hp x)]
  refine hd.deriv.trans ?_
  rw [flux,dy_mul (diff_dx (c2 hu)) (hm'.mul (diff_dy (c2 hu))),force,CapField.normal,density,pot,
    commute (c2 hu)]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  norm_num
  rw [he]
  ring

lemma dilation (hm : ContDiff ℝ ∞ M) (hv : ContDiff ℝ ∞ V) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, M x ≠ 0) (x : Pt) :
    dx (moment M u) x =
      5 * (M * density M V u) x + 4 * M x * momentum M u x^2 -
      M x * (2 * V x + x.2 * dy V x) * u x^2 -
      x.2 * dy M x * density M V u x - dilate u x * force M V u x +
      dy (current M V u) x := by
  have hm' := hm.differentiable (by simp)
  have hu' := hu.differentiable (by simp)
  have hreg : ContDiff ℝ ∞ (momentum M u) := (dx_smooth hu).div hm hp
  have hs := hreg.differentiable (by simp)
  have hx := slice_y hu' x
  have hy := slice_y (diff_dy (c2 hu)) x
  have hz := hasDerivAt_id' x.2
  have hk := slice_y hm' x
  have hw := slice_y (hv.differentiable (by simp)) x
  have ha := (slice_x hs x).mul (((slice_x hu' x).const_mul 2).add
    ((slice_x (diff_dy (c2 hu)) x).const_mul x.2))
  have hb := ((hk.mul hy).mul ((hx.const_mul 2).add (hz.mul hy))).neg.add
    (hz.mul (hk.mul (((((hy.pow 2).div_const 2).add (hw.mul (hx.pow 2))).sub
      ((hx.pow 3).div_const 3)).add (((slice_y hs x).pow 2).div_const 2))))
  have h₁ : dx (moment M u) x = _ := ha.deriv
  have h₂ : dy (current M V u) x = _ := hb.deriv
  have he : dx u = M * momentum M u := by
    ext z
    simp only [Pi.mul_apply,momentum,Pi.div_apply,mul_div_cancel₀ _ (hp z)]
  rw [h₁,h₂,commute (c2 hu),he,dy_mul hm' hs,force,CapField.normal,
    dy_mul hm' (diff_dy (c2 hu))]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,density,pot,dilate]
  norm_num
  ring

end Tangential.SelectStress
