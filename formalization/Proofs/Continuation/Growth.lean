module
public import Proofs.Orbits.Classification

/-! Subexponential growth in the tangential variable is stable under
the polynomial factors that occur on changing physical speed. -/
@[expose] public noncomputable section
namespace Tangential
open Set
variable {f g : Field} {c : Cells}

def SubexpZ (f : Field) := ∀ ν : ℝ, 0 < ν →
  ∃ C : ℝ, 0 < C ∧ ∀ p, |f p| ≤ C * Real.exp (ν * |p.2|)

lemma BoundedField.subexp (h : BoundedField f) : SubexpZ f := by
  obtain ⟨B,hB⟩ := h
  intro ν hν
  refine ⟨|B|+1,by positivity,fun p => ?_⟩
  exact (hB p trivial).trans (((le_abs_self B).trans (lt_add_one _).le).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))

lemma SubexpZ.add (h : SubexpZ f) (k : SubexpZ g) : SubexpZ (f+g) := by
  intro ν hν
  obtain ⟨A,hA,ha⟩ := h ν hν
  obtain ⟨B,hB,hb⟩ := k ν hν
  refine ⟨A+B,by positivity,fun p => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha p) (hb p))

lemma SubexpZ.smul (h : SubexpZ f) (a : ℝ) : SubexpZ (a • f) := by
  intro ν hν
  obtain ⟨A,hA,ha⟩ := h ν hν
  refine ⟨(|a|+1)*A,by positivity,fun p => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul (lt_add_one _).le (ha p) (abs_nonneg _) (by positivity)

lemma SubexpZ.linear (h : SubexpZ f) : SubexpZ ((Prod.snd : Field)*f) := by
  intro ν hν
  obtain ⟨A,hA,ha⟩ := h (ν/2) (half_pos hν)
  refine ⟨(ν/2)⁻¹*A,by positivity,fun p => ?_⟩
  have hb : |p.2| ≤ (ν/2)⁻¹*Real.exp (ν/2*|p.2|) := by
    rw [le_inv_mul_iff₀ (half_pos hν)]
    exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  rw [Pi.mul_apply,abs_mul]
  apply (mul_le_mul hb (ha p) (abs_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← Real.exp_add,← add_mul,add_halves]

lemma SubexpZ.scale (h : SubexpZ f) {r : ℝ} (hr : 0 < r) : SubexpZ (dilate f r) := by
  intro ν hν
  obtain ⟨A,hA,ha⟩ := h (ν/r) (div_pos hν hr)
  refine ⟨A,hA,fun p => ?_⟩
  simpa only [dilate,abs_mul,abs_of_pos hr,← mul_assoc,div_mul_cancel₀ _ hr.ne']
    using ha (r*p.1,r*p.2)

lemma SubexpZ.normalized (h : SubexpZ f) (hc : c.Lines) : SubexpZ (c.normalized f) := by
  rw [c.normalize_eq]
  exact (h.scale hc.unitScale_pos).smul _

end Tangential
