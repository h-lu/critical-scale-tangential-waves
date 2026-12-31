module
public import Proofs.PairEnds.Decay

/-! Nonzero Gaussian section data and conversion of one-sided bounds to physical variables. -/
@[expose] public noncomputable section
namespace Tangential.PairEnds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation ModeWeight

variable {c : Cells} {W V f : Field} {σ : Line} {a ν C k x y t : ℝ}

lemma normalized (hc : c.Lines) (hw : Matched (c.U W)) :
    c.NormalizedDeficit (c.normalized W) := by
  rcases (hc.matched_iff _).mp hw with rfl|h
  · have h0 : c.normalized 0 = 0 := by ext; simp [Cells.normalized]
    rw [h0]
    exact ⟨⟨0,by simp [Uniform]⟩,contDiff_const,by simp [lap]⟩
  exact hc.normalized h

lemma data_smul (k t : ℝ) (f : Field) :
    sectionData (k • f) t = k • sectionData f t := by
  simp only [sectionData,dy_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  rfl

lemma read (hc : c.Lines) (hw : Matched (c.U W)) (hv : Matched (c.U V))
    (h : W ≠ V) (he : k • f = c.normalized W - c.normalized V) (t : ℝ) :
    sectionData f t ≠ 0 := by
  intro hz
  obtain ⟨ν,hν,hu⟩ := hc.unique_data
  have hu₁ := normalized hc hw
  have hu₂ := normalized hc hv
  have hd := hu₁.subtract hu₂ hν.le
  have h0 : c.DifferenceField (c.normalized W) (c.normalized V) ν 0 := by
    simpa only [sub_self] using hd.sub hd
  have hr : c.normalized W - c.normalized V = 0 := by
    apply (hu _ _ hu₁ hu₂ t).1 _ _ hd h0
    rw [← he,data_smul,hz,smul_zero]
    simpa only [zero_smul] using (data_smul 0 t f).symm
  apply h
  rw [← hc.unscale_normalized W,← hc.unscale_normalized V,sub_eq_zero.mp hr]

lemma fast (hc : c.Lines) (he : k • f = c.normalized W - c.normalized V)
    {d : ℝ} (hd : 0 < d) (hb : ∀ p, |f p| ≤ exp (a*p.2+(C-d*|p.1|))) :
    FastDecay W V (a*√c.v₀) := by
  have hr := sqrt_pos.mpr hc.v₀_pos
  refine ⟨|k| * c.v₀*exp C,fun p => ?_⟩
  let q : Pt := (p.1*√c.v₀,p.2*√c.v₀)
  have ht := congrFun he q
  simp only [q,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Cells.normalized,
    mul_div_cancel_right₀ _ hr.ne',← sub_div] at ht
  rw [← (eq_div_iff hc.v₀_pos.ne').mp ht,abs_mul,abs_mul,abs_of_pos hc.v₀_pos]
  have hle : |f q| ≤ exp C * exp (a*√c.v₀*p.2) := by
    refine (hb q).trans ?_
    rw [← exp_add,exp_le_exp]
    dsimp [q]
    linarith [mul_nonneg hd.le (abs_nonneg (p.1*√c.v₀))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (abs_nonneg k)) hc.v₀_pos.le).trans ?_
  exact le_of_eq (by ring)

end Tangential.PairEnds
