module
public import Proofs.Band.Quadratic

/-! Combine the two ends of a twisted mode at a single point.
The factor inverse to the multiplier gap cancels in the normal
derivative by the jump formula. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist Tail
open scoped Topology ContDiff
variable {c : Cells} {T β a M : ℝ} {v : CField} {W : Field}

def weight (c : Cells) (T β : ℝ) : ℂ := (amp c T : ℂ) / gap β

def fold (c : Cells) (T β : ℝ) (v : CField) : Field :=
  (Complex.re ∘ (weight c T β • v)) +
  stretch (-1) (Complex.re ∘ ((weight c T β * multiplier β) • v))

def test (c : Cells) (T β : ℝ) (W : Field) (v : CField) :=
  fold c T β (defect W v)

lemma norm_weight (c : Cells) (T β : ℝ) : ‖weight c T β‖ = (width c T β)⁻¹ := by
  rw [weight,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp_pos ..),width,inv_div]

lemma fold_bound (c : Cells) (β : ℝ) (h : size T v M) :
    Uniform (window T) (fold c T β v) (2*M/width c T β) := by
  intro p hp
  have hn : (p.1,-p.2) ∈ window T := by
    change |-p.2| ≤ _
    rw [abs_neg]; exact hp
  simp only [fold,Pi.add_apply,stretch_apply,neg_one_mul,Function.comp_apply,
    Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
  rw [norm_mul,norm_mul,norm_mul,norm_weight,unit_mul,mul_one]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (h p hp) (by
    rw [← norm_weight]; positivity)) (mul_le_mul_of_nonneg_left (h _ hn) (by
    rw [← norm_weight]; positivity)))
  exact le_of_eq (by ring)

lemma fold_core (c : Cells) (T β : ℝ) (h : RapidField v) : Core 0 (fold c T β v) :=
  (h.smul _).1.add (h.smul _).1.reverse

lemma cdy_weight (h : RapidField v) (z : ℂ) :
    dy (Complex.re ∘ (z • v)) = Complex.re ∘ (z • cdy v) := by
  rw [← re_cdy (h.smul z).diff]
  exact funext fun p => congrArg Complex.re
    ((c_slice_y h.diff p).hasDerivAt.const_smul z).deriv

lemma Mode.test_end (h : Mode c T β a W v) (s : ℝ) :
    test c T β W v (s,T/2) = 2*(weight c T β*v (s,T/2)).re := by
  have hd := (h.seam s).symm.trans (h.boundary_value s)
  simp only [test,fold,Pi.add_apply,stretch_apply,neg_one_mul,Function.comp_apply,
    Pi.smul_apply,smul_eq_mul,mul_assoc,hd,h.boundary_value,two_mul]

lemma Mode.test_deriv (h : Mode c T β a W v) (hc : c.Lines)
    (hb : ¬IntegerTwist β) (s : ℝ) :
    dy (test c T β W v) (s,T/2) = -trace c T (dy (dy W)) s := by
  have hd := h.rapid_defect hc
  unfold test fold
  rw [dy_add (hd.smul _).1.diff (hd.smul _).1.reverse.diff,dy_stretch,
    cdy_weight hd,cdy_weight hd]
  simp only [Pi.add_apply,stretch_apply,neg_one_mul,Function.comp_apply,Pi.smul_apply,smul_eq_mul]
  rw [← sub_eq_add_neg,← Complex.sub_re,mul_assoc,← mul_sub,h.jump,
    ← mul_assoc,mul_neg,weight,div_mul_cancel₀ _ (gap_nonzero hb)]
  simp [trace]

end Tangential.Band
