module
public import Proofs.Band.Fold

/-! Equation of the real combination, with the upper line operator
on the left. Its forcing will be exponentially localized. -/
@[expose] public noncomputable section
namespace Tangential.Band
open Set Filter MeasureTheory Floquet Twist Tail Real
open scoped Topology ContDiff
variable {c : Cells} {T β a M : ℝ} {v : CField} {W : Field}

def forcing (c : Cells) (T β a : ℝ) (W : Field) (v : CField) : Field :=
  (2:ℝ) • (W*test c T β W v) + a • fold c T β v

lemma Mode.forcing_core (h : Mode c T β a W v) (hc : c.Lines) :
    Core 0 (forcing c T β a W v) := by
  have hw := h.wave.1.core hc.isUpper (T:=0) (by ext p; simp [shift])
  exact ((hw.mul (fold_core c T β (h.rapid_defect hc))).smul 2).add
    ((fold_core c T β (h.rapid hc)).smul a)

lemma Mode.pde (h : Mode c T β a W v) (hc : c.Lines) :
    lap (test c T β W v) =
      (2:ℝ) • (liftLine c.upper * test c T β W v) - forcing c T β a W v := by
  have hd := h.rapid_defect hc
  have he (z : ℂ) (p : Pt) :
      err c W (Complex.re ∘ (z • defect W v)) p = -a*(z*v p).re := by
    rw [err_sub hc h.wave h.eq,real_eq h.eq]
  ext p
  have h₁ := he (weight c T β) p
  have h₂ := he (weight c T β*multiplier β) (p.1,-p.2)
  unfold forcing test fold
  rw [lap_add (c2 (hd.smul _).1.smooth).contDiffAt (c2 (hd.smul _).1.reverse.smooth).contDiffAt]
  simp only [err,lap,dx_stretch,ddy_stretch,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    Pi.mul_apply,smul_eq_mul,stretch_apply,neg_one_mul,neg_sq,one_pow,one_mul,
    Function.comp_apply,Cells.U,liftLine,h.wave.2.2.2.1 _ _] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

namespace Family
variable (r : Family c)

def H (n : ℕ) := test c (r.T n) (r.β n) (r.W n) (r.v n)
def S (n : ℕ) := forcing c (r.T n) (r.β n) (r.a n) (r.W n) (r.v n)
lemma core (n : ℕ) : Core 0 (r.H n) := fold_core _ _ _ ((r.mode n).rapid_defect r.lines)
lemma src_core (n : ℕ) : Core 0 (r.S n) := (r.mode n).forcing_core r.lines

lemma H_bound : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, Uniform (window (r.T n)) (r.H n) M := by
  obtain ⟨C,hC,hc⟩ := r.error_bound
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc] with n hn
  have hh := fold_bound c (r.β n) hn
  rw [← mul_assoc,show width c (r.T n) (r.β n) = r.d n from rfl,
    mul_div_cancel_right₀ _ (r.d_pos n).ne'] at hh
  exact hh

lemma forcing_bound :
    ∃ K b : ℝ, 0 < K ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ p ∈ window (r.T n),
      |r.S n p| ≤ K*exp (-b*|p.2|) := by
  obtain ⟨C,b,hC,hb,he⟩ := r.lines.end_estimate r.pulse
  obtain ⟨M,hM,hm⟩ := r.H_bound
  obtain ⟨B,hB,hh⟩ := r.bounded
  obtain ⟨D,hD,hd⟩ := r.quadratic
  have hμ := r.lines.mu_pos
  refine ⟨2*C*M+4*D*B,min c.μ b,by positivity,lt_min hμ hb,?_⟩
  filter_upwards [r.top.eventually he,hm,hh,hd] with n hw hH hv ha p hp
  have hu := (fold_bound c (r.β n) hv) p hp
  have hs := r.d_pos n
  have h₁ := mul_le_mul (hw _ (.inl (r.wave n)) p hp) (hH p hp) (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul ha hu (abs_nonneg _) (by positivity)
  have h₃ : D*r.d n^2*(2*B/r.d n) = 2*D*B*r.d n := by field_simp
  change _ ≤ D*r.d n^2*(2*B/r.d n) at h₂
  rw [h₃] at h₂
  have h₄ : r.d n ≤ 2*exp (-(min c.μ b)*|p.2|) := by
    apply (width_le c (r.T n) (r.β n)).trans
    rw [amp,div_eq_mul_inv,← exp_neg]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
    have hp' : |p.2| ≤ r.T n/2 := hp
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left c.μ b) (abs_nonneg p.2),
      mul_le_mul_of_nonneg_left hp' hμ.le]
  have h₅ : exp (-b*|p.2|) ≤ exp (-(min c.μ b)*|p.2|) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (abs_nonneg _))
  unfold S forcing
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Pi.mul_apply]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change 2 * (|r.W n p| * |r.H n p|) + _ ≤ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*D*B by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ C*M by positivity)]

end Family
end Tangential.Band
