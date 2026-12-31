module
public import Proofs.Direction.Divide
public import Proofs.Stress.Sign

/-! A positive unit vector spanning the first nonzero tangential jet at a turning section. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


def Signed (f : Field) (z : ℝ) :=
  ∃ σ : ℝ, |σ| = 1 ∧ ∀ s : ℝ, 0 < σ * f (s,z)

def Simple (f : Field) (z : ℝ) :=
  Signed f z ∨ ((∀ s, f (s,z) = 0) ∧ Signed (dy f) z)

def Aligned (f R : Field) (z : ℝ) :=
  ∃ a : ℝ, (∀ s, f (s,z) = a * R (s,z)) ∧
    (a = 0 → ∃ b : ℝ, b ≠ 0 ∧ ∀ s, dy f (s,z) = b * R (s,z))

structure Frame (f R : Field) : Prop where
  pos : ∀ p, 0 < R p
  unit : ∀ z, proj R R z = 1
  aligned : ∀ z, Aligned f R z

variable {f R : Field} {z : ℝ}

lemma Signed.of_pos (h : ∀ s, 0 < f (s,z)) : Signed f z :=
  ⟨1,abs_one,fun s => by simpa using h s⟩

lemma Signed.of_neg (h : ∀ s, f (s,z) < 0) : Signed f z :=
  ⟨-1,by simp,fun s => by simpa using h s⟩

lemma Signed.unit (h : Signed f z) (hf : SmoothRapid f) :
    ∃ g : Line, (∀ s, 0 < g s) ∧ (∫ s, g s * g s) = 1 ∧
      ∃ a : ℝ, a ≠ 0 ∧ ∀ s, f (s,z) = a*g s := by
  obtain ⟨σ,hσ,h⟩ := h
  have hn (s) : f (s,z) ≠ 0 := right_ne_zero_of_mul (h s).ne'
  have hp : 0 < sectionSq f z := hf.square.decay.positive
    (fun s => mul_self_pos.mpr (hn s))
  let a := σ * √(sectionSq f z)
  have hs : σ ^ 2 = 1 := by rw [← sq_abs,hσ,one_pow]
  have ha : a ^ 2 = sectionSq f z := by
    unfold a
    rw [mul_pow,hs,one_mul,Real.sq_sqrt hp.le]
  have h0 : a ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at ha
    exact hp.ne ha
  refine ⟨fun s => f (s,z)/a,fun s => ?_,?_,a,h0,fun s => (mul_div_cancel₀ _ h0).symm⟩
  · dsimp only
    rw [show f (s,z) / a = σ * f (s,z) / √(sectionSq f z) by
      apply (div_eq_div_iff h0 (Real.sqrt_pos.mpr hp).ne').mpr
      unfold a
      linear_combination -f (s,z) * √(sectionSq f z) * hs]
    exact div_pos (h s) (Real.sqrt_pos.mpr hp)
  · simp only [div_mul_div_comm,← pow_two a,ha,integral_div]
    exact div_self hp.ne'

theorem frame_exists (hf : SmoothRapid f) (hs : ∀ z, Simple f z) :
    ∃ R, Frame f R := by
  have ex (z : ℝ) : ∃ g : Line, (∀ s, 0 < g s) ∧ (∫ s, g s * g s) = 1 ∧
      Aligned f (fun x => g x.1) z := by
    rcases hs z with h|⟨hz,h⟩
    · obtain ⟨g,hp,hu,a,ha,hh⟩ := h.unit hf
      exact ⟨g,hp,hu,a,hh,fun h0 => (ha h0).elim⟩
    · obtain ⟨g,hp,hu,a,ha,hh⟩ := h.unit hf.y
      exact ⟨g,hp,hu,0,fun s => by simp [hz],fun _ => ⟨a,ha,hh⟩⟩
  choose g hp hu hh using ex
  exact ⟨fun x => g x.2 x.1,fun p => hp _ _,hu,hh⟩

end Tangential.Deformation

