module
public import Proofs.Small.Separation

/-! The even-index sector is bounded away from zero on both sides.
In the odd-index sector only the first cosine of the first mode
can lie below six. -/
public noncomputable section
namespace Tangential.Small.Expansion
open Spectral Galerkin
open scoped RealInnerProductSpace
variable {c : Cells} {b : Frame c tau} {z x : Space} {a : ℝ} (u : Expansion c.upper)

lemma high (hv : IsUpper c.upper) (ha : 262/100 ≤ a)
    (i : ℕ) {j : ℤ} (hj : 2 ≤ j) : 6 ≤ u.level a (i,j) := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 2) ha (by norm_num) (by positivity)
  change 6 ≤ u.l (i+1)+(j:ℝ)^2*a
  linarith only [hh,normal_min hv u.h (i+1) (Nat.succ_pos _)]

lemma even_gap (hz : (b.B z : Field) = liftLine X₀) (ha : 262/100 ≤ a)
    (hl : u.l 1 ≤ -27/10) (hx : Grade 1 (b.B x)) :
    27/10 * ‖b.R x‖ ≤ ‖P b a z x‖ := by
  apply u.gap hz
  rintro ⟨i,j⟩ he
  obtain ⟨hv,hj,_,h₁⟩ := u.active hx he
  rw [abs_of_pos (by norm_num : (0:ℝ)<27/10)]
  have hn : j ≠ 1 := fun e => h₁ e (by norm_num)
  rcases eq_or_ne j 0 with rfl|h
  · simp only [level,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,add_zero]
    rcases eq_or_ne i 0 with rfl|hi
    · exact (by linarith only [hl] : 27/10 ≤ -u.l 1).trans (neg_le_abs _)
    exact le_trans (by linarith only [normal_next b.lines.isUpper u.h (by omega : 1 < i+1) hv] :
      27/10 ≤ u.l (i+1)) (le_abs_self _)
  exact (le_trans (by norm_num) (u.high b.lines.isUpper ha i (by omega : 2 ≤ j))).trans
    (le_abs_self _)

lemma odd_level (hz : (b.B z : Field) = liftLine X₀) (ha : 262/100 ≤ a)
    (hx : Grade (-1) (b.B x)) (ho : ⟪b.R x,u.first⟫ = 0) :
    6*‖b.R x‖^2 ≤ ⟪P b a z x,b.R x⟫ := by
  apply u.lower hz
  rintro ⟨i,j⟩ he
  obtain ⟨hv,hj,h₀,_⟩ := u.active hx he
  have hn : j ≠ 0 := fun e => h₀ e (by norm_num)
  rcases eq_or_ne j 1 with rfl|h
  · have hi : 1 < i+1 := by
      by_contra hh
      have : i = 0 := by omega
      subst i
      exact he ho
    simp only [level,Int.cast_one,one_pow,one_mul]
    linarith only [ha,normal_next b.lines.isUpper u.h hi hv]
  exact u.high b.lines.isUpper ha i (by omega)

end Tangential.Small.Expansion
