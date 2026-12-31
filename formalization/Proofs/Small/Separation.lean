module
public import Proofs.Small.Diagonal

/-! Parseval estimates, with one distinguished product mode. -/
@[expose] public noncomputable section
namespace Tangential.Small
open Spectral Galerkin MeasureTheory
open scoped RealInnerProductSpace

structure Expansion (V : Line) where
  l : ℕ → ℝ
  e : ℕ → Line
  h : ModeList (V-X₀) l e
  m : HilbertBasis (ℕ × ℤ) ℝ Space
  rep : ∀ i, Rep (m i) (mode tau (e (i.1+1)) i.2)

theorem expansion {V : Line} (hv : IsUpper V) : Nonempty (Expansion V) := by
  obtain ⟨l,e,h⟩ := (confines hv).mode_list
  obtain ⟨m,hm⟩ := (basis hv h).hilbert
  exact ⟨⟨l,e,h,m,hm⟩⟩

namespace Expansion
variable {V : Line} {c : Cells} {b : Frame c tau} {z x : Space}
  {a d s : ℝ} (u : Expansion c.upper)

def level (a : ℝ) (i : ℕ × ℤ) := u.l (i.1+1)+(i.2:ℝ)^2*a
def first : Space := u.m (0,1)

lemma eqn (hz : (b.B z : Field) = liftLine X₀) (a : ℝ) (x : Space) (i : ℕ × ℤ) :
    ⟪P b a z x,u.m i⟫ = u.level a i * ⟪b.R x,u.m i⟫ :=
  mode_diagonal hz (u.h.mode _ (Nat.succ_pos _)).1 (u.rep i) a x

lemma lower (hz : (b.B z : Field) = liftLine X₀)
    (h : ∀ i, ⟪b.R x,u.m i⟫ ≠ 0 → d ≤ u.level a i) :
    d*‖b.R x‖^2 ≤ ⟪P b a z x,b.R x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ ((u.m.hasSum_inner_mul_inner (b.R x) _).mul_left d)
    (u.m.hasSum_inner_mul_inner (P b a z x) _)
  intro i
  rw [u.eqn hz,real_inner_comm (b.R x),← sq,mul_assoc,← sq]
  by_cases he : ⟪b.R x,u.m i⟫ = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (h i he) (sq_nonneg _)

lemma gap (hz : (b.B z : Field) = liftLine X₀)
    (h : ∀ i, ⟪b.R x,u.m i⟫ ≠ 0 → |d| ≤ |u.level a i|) :
    d*‖b.R x‖ ≤ ‖P b a z x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ ((u.m.hasSum_inner_mul_inner (b.R x) _).mul_left (d^2))
    (u.m.hasSum_inner_mul_inner (P b a z x) _)
  intro i
  rw [real_inner_comm (b.R x),real_inner_comm (P b a z x),← sq,← sq,u.eqn hz,mul_pow]
  by_cases he : ⟪b.R x,u.m i⟫ = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h i he)) (sq_nonneg _)

lemma first_le (hz : (b.B z : Field) = liftLine X₀) (x : Space) :
    u.l 1*‖b.R x‖^2 ≤ ⟪P b 0 z x,b.R x⟫ := by
  apply u.lower hz
  intro i _
  rw [level,mul_zero,add_zero]
  exact u.h.inc.monotoneOn (show (1:ℕ) ∈ Set.Ici 1 from Nat.le_refl _)
    (Nat.succ_pos _) (Nat.succ_pos _)

lemma active (hx : Grade s (b.B x)) {i : ℕ} {j : ℤ} (he : ⟪b.R x,u.m (i,j)⟫ ≠ 0) :
    Function.Even (u.e (i+1)) ∧ 0 ≤ j ∧ (j = 0 → s*1 ≠ 1 → False) ∧
      (j = 1 → s*(-1) ≠ 1 → False) := by
  have ht : Rep (b.R x) (b.B x) := b.R_ae _
  rw [ht.inner (u.rep _)] at he
  refine ⟨(parity b.lines.isUpper (u.h.mode (i+1) (Nat.succ_pos _)).1).resolve_right
    (fun ho => he (hx.odd ho j)),not_lt.mp (fun hj => he (hx.sine (b.period _) _ hj)),?_,?_⟩
  · rintro rfl h
    exact he (hx.mismatch (b.period _) (b.B_l2 x) (u.rep (i,0)).mem h (shift_zero _))
  rintro rfl h
  exact he (hx.mismatch (b.period _) (b.B_l2 x) (u.rep (i,1)).mem h (shift_one _))

end Expansion
end Tangential.Small
