module
public import Proofs.Moments.Envelope

/-! Exact correspondence between the unscaled deficit and the normalized
PDE, including the zero solution and bounds for all derivatives. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff
variable {f : Field} {r : ℝ} {n : ℕ}

lemma BoundedField.rescale (h : BoundedField f) (a r : ℝ) : BoundedField (a • dilate f r) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨|a| * B,fun x _ => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _ trivial) (abs_nonneg _)

lemma Axial.rescale (h : Axial f) (a r : ℝ) : Axial (a • dilate f r) :=
  ⟨(smooth_dilate h.smooth r).const_smul a,fun s z => by simp [dilate,h.even]⟩

lemma Rates.Rapid.rescale (h : Rates.Rapid (fun _ : Unit => f)) (a : ℝ) (hr : 0 < r) :
    Rates.Rapid (fun _ : Unit => a • dilate f r) := by
  intro b hb
  obtain ⟨C,hC,h⟩ := h (b/r) (by positivity)
  refine ⟨(|a|+1)*C,by positivity,fun i x => ?_⟩
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  have he := h i (r*x.1,r*x.2)
  dsimp only at he
  rw [abs_mul,abs_of_pos hr,show -(b/r)*(r*|x.1|) = -b*|x.1| by field_simp] at he
  exact mul_le_mul (lt_add_one _).le he (abs_nonneg _) (by positivity)

lemma Rates.Higher.rescale (h : Rates.Higher Rates.Rapid n (fun _ : Unit => f))
    (a : ℝ) (hr : 0 < r) : Rates.Higher Rates.Rapid n (fun _ : Unit => a • dilate f r) := by
  induction n generalizing f a with
  | zero => exact ⟨fun _ => (smooth_dilate (h.1 ()) r).const_smul a,h.2.rescale a hr⟩
  | succ n ih =>
    refine ⟨ih h.1 _,?_,?_⟩
    · simp only [dx_smul,dx_dilate (h.diff ()),smul_smul]
      exact ih h.2.1 _
    · simp only [dy_smul,dy_dilate (h.diff ()),smul_smul]
      exact ih h.2.2 _

lemma higher_zero (n : ℕ) : Rates.Higher Rates.Rapid n (fun _ : Unit => (0:Field)) := by
  induction n with
  | zero =>
    exact ⟨fun _ => contDiff_const,fun b _ => ⟨1,one_pos,fun _ _ => by simp; positivity⟩⟩
  | succ n ih =>
    have he : dx 0 = 0 := by ext; simp [dx]
    have ht : dy 0 = 0 := by ext; simp [dy]
    exact ⟨ih,by simp only [he]; exact ih,by simp only [ht]; exact ih⟩

namespace Cells
variable {c : Cells} {w W : Field}
def unscale (c : Cells) (w : Field) : Field := c.v₀ • dilate w (Real.sqrt c.v₀)

namespace Lines
variable (hc : c.Lines)
include hc

lemma normalize_unscale (w : Field) : c.normalized (c.unscale w) = w := by
  ext x
  simp only [normalized,unscale,Pi.smul_apply,smul_eq_mul,dilate]
  have hv := hc.v₀_pos
  have h := Real.sqrt_pos.mpr hv
  rw [mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  field_simp

lemma unscaled (hw : c.NormalizedDeficit w) : DeficitPDE c.upper (c.unscale w) := by
  have hp := hc.v₀_pos
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨(smooth_dilate hw.2.1 (Real.sqrt c.v₀)).const_smul c.v₀,fun x => ?_⟩
  let y : Pt := (Real.sqrt c.v₀*x.1,Real.sqrt c.v₀*x.2)
  have he := (hw.2.2 y).2
  have hv : c.V y.1 = 2*c.upper x.1/c.v₀ := by
    rw [V,show y.1 = _ from rfl,mul_div_cancel_left₀ _ hs.ne']
  rw [hv] at he
  rw [unscale,lap_smul,lap_dilate hw.2.1,Real.sq_sqrt hp.le]
  simp only [Pi.smul_apply,smul_eq_mul,dilate]
  field_simp at he
  dsimp [y] at he
  linear_combination c.v₀ * he

lemma normalized (hW : PositiveCell c.upper W) : c.NormalizedDeficit (c.normalized W) := by
  have hp := hc.v₀_pos
  rw [normalize_eq]
  refine ⟨hW.2.1.rescale _ _,(smooth_dilate hW.1.1 c.unitScale).const_smul c.v₀⁻¹,fun x => ?_⟩
  rw [lap_smul,lap_dilate hW.1.1,hc.unitScale_sq,V_scale]
  simp only [Pi.smul_apply,smul_eq_mul,dilate,scaleLine]
  refine ⟨mul_nonneg (inv_pos.mpr hp).le (hW.2.2 _).le,?_⟩
  have he := hW.1.2 (c.unitScale*x.1,c.unitScale*x.2)
  dsimp only at he
  linear_combination c.v₀⁻¹^2 * he

end Lines

namespace NormalizedDeficit
variable (hw : c.NormalizedDeficit w) (hc : c.Lines)
include hw hc

lemma reduction : w = 0 ∨ ∃ W : Field, PositiveCell c.upper W ∧ w = c.normalized W := by
  have hb : BoundedField (c.unscale w) := hw.1.rescale _ _
  have hv := hc.isUpper
  rcases (hc.unscaled hw).alternative hb hv.continuous (fun s => (hv.pos s).le) with h|h
  · left
    rw [← hc.normalize_unscale w,h]
    ext x
    simp [normalized]
  exact .inr ⟨_,h,(hc.normalize_unscale w).symm⟩

lemma axial : Axial w := by
  rcases hw.reduction hc with rfl|⟨W,hW,rfl⟩
  · exact axial_const 0
  rw [normalize_eq]; exact (hW.axial hc.isUpper).rescale _ _

lemma higher (n : ℕ) : Rates.Higher Rates.Rapid n (fun _ : Unit => w) := by
  rcases hw.reduction hc with rfl|⟨W,hW,rfl⟩
  · exact higher_zero _
  rw [normalize_eq]
  exact (hW.higher hc.isUpper _).rescale _ hc.unitScale_pos

lemma complete (z : ℝ) : CompletelyMonotone (fun s => w (s,z)) := by
  rcases hw.reduction hc with rfl|⟨W,hW,rfl⟩
  · intro n s _
    change 0 ≤ Gamma^[n] 0 s
    rw [Function.iterate_fixed Gamma_zero]
    exact le_rfl
  rw [normalize_eq]
  exact (hW.complete hc.isUpper (c.unitScale*z)).rescale (inv_pos.mpr hc.v₀_pos).le hc.unitScale_pos

lemma moments (z : ℝ) : ∃ μ, GaussianMoments (fun s => w (s,z)) μ :=
  (hw.complete hc z).measure ((hw.axial hc).section_even z)

lemma max_normal (x : Pt) : w x ≤ w (0,x.2) :=
  (hw.complete hc x.2).bound ((hw.axial hc).section_even _) x.1

lemma strict : w = 0 ∨ ∀ x, 0 < w x := by
  rcases hw.reduction hc with h|⟨W,hW,rfl⟩
  · exact Or.inl h
  exact .inr fun x => div_pos (hW.2.2 _) hc.v₀_pos

omit hc in
lemma nonneg (x : Pt) : 0 ≤ w x := (hw.2.2 x).1

omit hc in
lemma equation : lap w = w*(liftLine c.V-w) := by
  ext x
  rw [Pi.mul_apply,Pi.sub_apply,liftLine]
  linarith only [(hw.2.2 x).2]

end NormalizedDeficit

end Cells
end Tangential
