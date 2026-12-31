module
public import Proofs.Mixture.Log

/-! Comparison with the logarithmic slope by the already proved
half-plane barrier. It uses no conditions at tangential infinity. -/
@[expose] public noncomputable section
namespace Tangential.Cells
open Set
open scoped ContDiff
def diffSlope (c : Cells) (W : Field) := dx W + liftLine c.slopeMode*W

namespace Lines
variable {c : Cells} {W : Field} (hc : c.Lines) (hw : PositiveCell c.upper W)
include hc hw

lemma diffSlope_eq (x : Pt) :
    lap (c.diffSlope W) x =
      2*(c.upper x.1 - W x)*c.diffSlope W x + 2*deriv c.slopeMode x.1*c.diffSlope W x +
      c.slopeMode x.1 * W x^2 := by
  have hs := c2 (contDiff_line hc.slopeMode_smooth)
  have hx := c2 (dx_smooth (hw.smooth hc.isUpper))
  rw [diffSlope,lap_add (g := liftLine c.slopeMode*W) hx.contDiffAt (hs.mul hw.1.1).contDiffAt,lap_mul hs hw.1.1,
    lap_line,dx_line,dy_line,hw.lap_dx_eq hc.isUpper]
  simp only [liftLine,Pi.zero_apply,Pi.add_apply,Pi.mul_apply,hc.slopeMode_d2]
  linear_combination -c.slopeMode x.1 * hw.1.2 x

lemma diffSlope_bounded : ∃ B : ℝ, ∀ x ∈ right 0, c.diffSlope W x ≤ B := by
  obtain ⟨M,hM⟩ := hc.1.2.2
  let f : Field := fun x => 3+2*M+2*|x.1|
  have hf : NormalBound f :=
    (NormalBound.const _).add ((NormalBound.const _).mul NormalBound.abs_fst)
  have hd := (hw.normals hc.isUpper).2.1.add ((hw.normal_decay hc.isUpper).mul_left hf)
  obtain ⟨B,hB⟩ := hd.bounded
  refine ⟨B,fun x hx => le_trans ?_ ((le_abs_self _).trans (hB x trivial))⟩
  have h := hc.slopeMode_le x.1 hx
  have h1 := (le_abs_self _).trans (hM (x.1+1))
  rw [abs_of_nonneg (show 0 ≤ x.1+1 from add_nonneg hx one_pos.le)] at h1
  have h2 : c.slopeMode x.1 ≤ f x := by
    unfold f
    rw [abs_of_nonneg (show 0 ≤ x.1 from hx)]
    linarith only [h,h1]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 (hw.2.2 x).le)

theorem diffSlope_nonpos : ∀ x ∈ right 0, c.diffSlope W x ≤ 0 := by
  obtain ⟨p⟩ := Radial.barrier hw hc.isUpper
  have hr : ContDiff ℝ 2 (c.diffSlope W) :=
    (c2 (dx_smooth (hw.smooth hc.isUpper))).add
      ((c2 (contDiff_line hc.slopeMode_smooth)).mul hw.1.1)
  refine p.nonpos (closed_right _) hr (hc.diffSlope_bounded hw) ?_
    (B := 2*supAbs univ W) (mul_nonneg (by norm_num) hw.sup_pos.le) ?_ ?_
  · rintro ⟨s,z⟩ hs hi
    have h0 : s = 0 := ((show 0 ≤ s from hs).eq_or_lt.resolve_right
      (fun h => hi (in_right (x := (s,z)) h))).symm
    subst s
    simp [diffSlope,liftLine,hw.dx_zero hc.isUpper,hc.slopeMode_zero]
  · intro x _
    change _ ≤ 2*(c.upper x.1-W x)
    linarith only [hc.isUpper.pos x.1,(le_abs_self _).trans (hw.2.1.le_sup x)]
  intro x hx hp
  change 2*(c.upper x.1-W x)*c.diffSlope W x ≤ _
  rw [hc.diffSlope_eq hw]
  have hn : 0 ≤ x.1 := interior_subset hx
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_pos (mul_pos (by norm_num) (hc.slopeMode_rising _ hn)) hp).le)
    (mul_nonneg (hc.slopeMode_nonneg _ hn) (sq_nonneg _))

omit hw in
lemma mode_at_twelve {s : ℝ} (hs : 0 < s) (he : s^2 = 12) :
    7/20*s ≤ c.unitScale * c.slopeMode (c.unitScale*s) := by
  let x := c.unitScale*s
  have hx : 0 < x := mul_pos hc.unitScale_pos hs
  have h1 : 3 ≤ c.V s := by
    refine le_trans ?_ (hc.V_linear s)
    rw [he,Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h2 : 3*c.v₀ ≤ 2*c.upper x := by
    rw [V_scale,scaleLine] at h1
    change 3 ≤ 2*c.v₀⁻¹*c.upper x at h1
    have hv := hc.v₀_pos
    field_simp at h1; linarith only [h1]
  have h3 := hc.slopeMode_rising x hx.le
  rw [hc.slopeMode_eq] at h3
  change _ ≤ c.unitScale * c.slopeMode x
  apply le_of_sq_le_sq _ (mul_nonneg hc.unitScale_pos.le (hc.slopeMode_nonneg _ hx.le))
  rw [mul_pow,mul_pow,he,hc.unitScale_sq,← div_eq_inv_mul,le_div_iff₀ hc.v₀_pos]
  linarith only [h2,h3,hc.eigenvalue_le,hc.v₀_pos]

lemma scaled_slope {s : ℝ} (hs : 0 < s) (he : s^2 = 12) (z : ℝ) :
    7/20 * c.normalized W (s,z) ≤ radial (c.normalized W) (s,z) := by
  have ha : Axial (c.normalized W) := (hc.normalized hw).axial hc
  apply le_of_mul_le_mul_left _ hs
  rw [ha.coord (s,z),normalize_eq,dx_smul,dx_dilate (hw.axial hc.isUpper).diff]
  simp only [Pi.smul_apply,smul_eq_mul,dilate]
  let x := (c.unitScale*s,c.unitScale*z)
  have hh := hc.diffSlope_nonpos hw x (mul_pos hc.unitScale_pos hs).le
  rw [diffSlope,Pi.add_apply,Pi.mul_apply,liftLine] at hh
  have h1 := mul_le_mul_of_nonneg_right (hc.mode_at_twelve hs he) (hw.2.2 x).le
  have h2 := mul_nonpos_of_nonneg_of_nonpos hc.unitScale_pos.le hh
  have h3 : s*(7/20*W x) ≤ -(c.unitScale*dx W x) := by
    dsimp only [x] at h1 h2 ⊢
    linarith only [h1,h2]
  dsimp only [x] at h3
  linarith only [mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hc.v₀_pos).le]

end Lines

lemma NormalizedDeficit.third_term {c : Cells} {w : Field} (hw : c.NormalizedDeficit w)
    (hc : c.Lines) (z : ℝ) : 7/20*w (Real.sqrt 12,z) ≤ radial w (Real.sqrt 12,z) := by
  rcases hw.reduction hc with rfl|⟨W,hW,rfl⟩
  · rw [show radial 0 = 0 from radial_constant 0,Pi.zero_apply,mul_zero]
  exact hc.scaled_slope hW (by positivity) (Real.sq_sqrt (by norm_num)) _

end Tangential.Cells
