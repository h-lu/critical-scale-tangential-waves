module
public import Proofs.LocalFull
public import Proofs.DataFull

/-! Gaussian section data expressed in physical tangential distance.
A tangency of the scalar functions determines the full translated fields. -/
@[expose] public noncomputable section
namespace Tangential
open Filter Set Data MeasureTheory
open scoped Topology
variable {c : Cells} {f g : Field} {a b : ℝ}

lemma PositiveCell.reverse {V : Line} (hf : PositiveCell V f) : PositiveCell V (rev f) := by
  obtain ⟨C,hC⟩ := hf.2.1
  refine ⟨⟨rev_reg hf.1.1,fun x => ?_⟩,⟨C,fun x _ => hC _ trivial⟩,fun x => hf.2.2 _⟩
  rw [rev_lap hf.1.1]
  exact hf.1.2 (x.1,-x.2)

namespace Cells

def signal (c : Cells) (f : Field) (a : ℝ) := average (c.normalized f) (a*Real.sqrt c.v₀)
def lineValue (c : Cells) := c.signal (liftLine c.w₀) 0
def weight (c : Cells) : Line := fun s => Real.sqrt ((6/5)/tau) / c.v₀ * Egauss s

lemma signal_line (c : Cells) (a : ℝ) : c.signal (liftLine c.w₀) a = c.lineValue := rfl
lemma signal_zero (c : Cells) (a : ℝ) : c.signal 0 a = 0 := by simp [signal,average,normalized]
lemma signal_reverse (c : Cells) (f : Field) (a : ℝ) :
    c.signal (rev f) a = c.signal f (-a) := by
  simp only [signal,normalized,average,rev,neg_mul,neg_div]

namespace Lines
variable (hc : c.Lines)
include hc

lemma signal_eq (f : Field) (a : ℝ) :
    c.signal f a = ∫ s, c.weight s * f (s / Real.sqrt c.v₀,a) := by
  have hs := (Real.sqrt_pos.mpr hc.v₀_pos).ne'
  simp only [signal,average,Cells.normalized,weight,mul_div_cancel_right₀ _ hs,Rank.E_eq]
  apply integral_congr_ae
  filter_upwards with s
  ring

lemma signal_shift (f : Field) (a z : ℝ) :
    c.signal (shift f a) z = c.signal f (z+a) := by rw [hc.signal_eq,hc.signal_eq]; rfl

lemma signal_diff (hf : PositiveCell c.upper f) : Differentiable ℝ (c.signal f) := by
  intro x
  have h := average_deriv ((hc.normalized hf).reg hc le_rfl) (x*Real.sqrt c.v₀)
  exact (h.comp x ((hasDerivAt_id' x).mul_const (Real.sqrt c.v₀))).differentiableAt

lemma signal_deriv (hf : PositiveCell c.upper f) (a : ℝ) :
    deriv (c.signal f) a =
      deriv (average (c.normalized f)) (a*Real.sqrt c.v₀) * Real.sqrt c.v₀ := by
  have h := (average_deriv ((hc.normalized hf).reg hc le_rfl) (a*Real.sqrt c.v₀)).differentiableAt
  simpa only [one_mul] using! (h.hasDerivAt.comp a
    ((hasDerivAt_id' a).mul_const (Real.sqrt c.v₀))).deriv

lemma signal_shift_deriv (hf : PositiveCell c.upper f) (a z : ℝ) :
    deriv (c.signal (shift f a)) z = deriv (c.signal f) (z+a) := by
  rw [show c.signal (shift f a) = fun t => c.signal f (t+a) from funext (hc.signal_shift f a)]
  simpa only [mul_one] using! (((hc.signal_diff hf) (z+a)).hasDerivAt.comp z
    ((hasDerivAt_id' z).add_const a)).deriv

lemma signal_unique (hf : PositiveCell c.upper f) (hg : PositiveCell c.upper g)
    (hs : c.signal f a = c.signal g a) (hd : deriv (c.signal f) a = deriv (c.signal g) a) :
    f = g := by
  obtain ⟨_,_,hu⟩ := hc.unique_data
  rw [hc.signal_deriv hf,hc.signal_deriv hg] at hd
  have he := (hu _ _ (hc.normalized hf) (hc.normalized hg) (a*Real.sqrt c.v₀)).2 hs
    (mul_right_cancel₀ (Real.sqrt_pos.mpr hc.v₀_pos).ne' hd)
  rw [← hc.unscale_normalized f,← hc.unscale_normalized g,he]

lemma signal_contact (hf : PositiveCell c.upper f) (hg : PositiveCell c.upper g)
    (hs : c.signal f a = c.signal g b) (hd : deriv (c.signal f) a = deriv (c.signal g) b) :
    shift f a = shift g b := by
  apply hc.signal_unique (hf.shift a) (hg.shift b) (a:=0)
  · rwa [hc.signal_shift,hc.signal_shift,zero_add,zero_add]
  rwa [hc.signal_shift_deriv hf,hc.signal_shift_deriv hg,zero_add,zero_add]

lemma signal_axis (hf : PositiveCell c.upper f) (hd : deriv (c.signal f) a = 0) :
    EvenZ (shift f a) := by
  rw [hc.signal_deriv hf] at hd
  have hp := (Real.sqrt_pos.mpr hc.v₀_pos).ne'
  simpa only [mul_div_cancel_right₀ _ hp] using hc.reflect hc.rank_bounds hf
    ((mul_eq_zero.mp hd).resolve_right hp)

end Lines
end Cells
end Tangential
