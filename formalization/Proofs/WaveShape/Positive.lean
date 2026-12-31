module
public import Proofs.WaveShape.Angular

/-! Angular velocity and curvature of the nonlinear wave at every positive action. -/
@[expose] public noncomputable section
namespace Tangential.WaveShape
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath CylColumns

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {x : Pt} {Z : Pt}

variable {α β μ ε C B K L : ℝ} {φ ψ : Profile} {p : WPoint}
  {q : ℝ × ℝ × ℝ} {f : Line} {u : Field}

def freq (g : Geometry) (c : Cells) (y I : ℝ) := c.k (g.jy y I)
def pulse (g : Geometry) (c : Cells) (y I : ℝ) := c.W (tau / freq g c y I)

variable (d : Built g c A I₀) (hi : I ∈ Ioc 0 I₀)
include d hi

lemma local_mem (y : ℝ) : g.jy y I ∈ Ioo 0 c.jMax :=
  ⟨div_pos hi.1 (fourThirds_pos (d.geo.pos y)),
    (d.geo.local_action d.act (I:=I) ⟨hi.1.le,hi.2.trans_lt d.range.2⟩ y).2⟩

lemma positive (y : ℝ) : 0 < freq g c y I := d.act.k_pos (local_mem d hi y)

lemma wave (y : ℝ) : Wave c.upper (pulse g c y I) (tau / freq g c y I) :=
  d.act.planar.wave (d.act.physical (local_mem d hi y)).1

lemma front_value (y α : ℝ) : front d (face y I α) =
    twoThirds (g.κ y) * pulse g c y I (0,α / freq g c y I) := by
  have he := d.coeff.leading d.act d.geo d.range.2 (ρ:=1) ⟨zero_le_one,le_rfl⟩ y 0 α
    (I:=I) ⟨hi.1.le,hi.2⟩
  have hx : I / fourThirds (g.κ y) ≠ 0 := (local_mem d hi y).1.ne'
  simpa only [Geometry.Wpath,d.geo.path_one,mul_zero,Cells.F,ite_eq_right hx] using! he

omit d hi in
lemma along (hf : Differentiable ℝ u) (a b α : ℝ) :
    HasDerivAt (fun s => a*u (0,s/b)) (a*dy u (0,α/b)*(1/b)) α := by
  have hd := (slice_y hf (0,α/b)).comp α ((hasDerivAt_id' α).div_const b)
  rw [mul_assoc]
  exact hd.const_mul a

lemma slope_eq (y α : ℝ) : √(2*I)*slope d y I α = twoThirds (g.κ y) *
    dy (pulse g c y I) (0,α / freq g c y I) * (1 / freq g c y I) := by
  have h₀ := slope_deriv d (Ioc_subset_Icc_self hi) y α
  simp_rw [front_value d hi] at h₀
  exact h₀.unique (along ((wave d hi y).1.1.1.differentiable (by decide)) _ _ _)

lemma bend_eq (y α : ℝ) : √(2*I)*bend d y I α = twoThirds (g.κ y) *
    dy (dy (pulse g c y I)) (0,α / freq g c y I) *
      (1 / freq g c y I) * (1 / freq g c y I) := by
  have h₀ := bend_deriv d (Ioc_subset_Icc_self hi) y α
  simp_rw [slope_eq d hi] at h₀
  exact h₀.unique ((along (diff_dy (wave d hi y).1.1.1) _ _ _).mul_const _)

lemma falls (y : ℝ) (ha : α ∈ Ioo 0 π) : slope d y I α < 0 := by
  have hk := positive d hi y
  have hs := (wave d hi y).2.2.2.2 0 (α / freq g c y I)
    ⟨div_pos ha.1 hk,by
      rw [tau,div_right_comm,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact div_lt_div_of_pos_right ha.2 hk⟩
  apply neg_of_mul_neg_right _ (sqrt_nonneg (2*I))
  rw [slope_eq d hi]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (twoThirds_pos (d.geo.pos y)) hs)
    (one_div_pos.mpr hk)

lemma odd (y α : ℝ) : slope d y I (-α) = -slope d y I α := by
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos two_pos hi.1)).ne'
  rw [mul_neg,slope_eq d hi,slope_eq d hi,neg_div]
  have hw := wave d hi y
  rw [hw.2.2.2.1.odd (hw.1.1.1.differentiable (by decide)),mul_neg,neg_mul]

lemma top (y : ℝ) : bend d y I 0 < 0 := by
  have hh : WaveOrPulse c.upper (pulse g c y I) := Or.inl ⟨_,wave d hi y⟩
  have ht := neg_pos.mp (hh.crest_pos d.act.lines.isUpper 0)
  have hk := one_div_pos.mpr (positive d hi y)
  apply neg_of_mul_neg_right _ (sqrt_nonneg (2*I))
  rw [bend_eq d hi,zero_div]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (twoThirds_pos (d.geo.pos y)) ht) hk) hk

lemma bottom (y : ℝ) : 0 < bend d y I π := by
  have ht := (wave d hi y).trough_pos d.act.lines.isUpper 0
  have hk := one_div_pos.mpr (positive d hi y)
  apply pos_of_mul_pos_right _ (sqrt_nonneg (2*I))
  rw [bend_eq d hi,show π / freq g c y I = tau / freq g c y I / 2 by
    rw [tau,div_right_comm,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  exact mul_pos (mul_pos (mul_pos (twoThirds_pos (d.geo.pos y)) ht) hk) hk

end Tangential.WaveShape
