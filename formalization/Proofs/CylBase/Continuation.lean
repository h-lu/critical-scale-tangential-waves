module
public import Proofs.CylBase.Confinement

/-! Continuation of the inverse in finitely many steps, using a uniform lower norm bound. -/
@[expose] public noncomputable section
namespace Tangential.CylBase
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {P Q : E →L[ℝ] E} {C : ℝ}

omit [CompleteSpace E] in
lemma inverse_bound (hp : IsUnit P) (hC : 0 ≤ C) (hb : ∀ x, ‖x‖ ≤ C * ‖P x‖) :
    ‖(↑hp.unit⁻¹ : E →L[ℝ] E)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have he := hb ((↑hp.unit⁻¹ : E →L[ℝ] E) x)
  have hi : P * (↑hp.unit⁻¹ : E →L[ℝ] E) = 1 := hp.unit.mul_inv
  have hz : P ((↑hp.unit⁻¹ : E →L[ℝ] E) x) = x := DFunLike.congr_fun hi x
  rwa [hz] at he

lemma nearby (hp : IsUnit P) (hC : 0 ≤ C) (hb : ∀ x, ‖x‖ ≤ C * ‖P x‖)
    (hq : C * ‖P-Q‖ < 1) : IsUnit Q := by
  let R : E →L[ℝ] E := ↑hp.unit⁻¹
  have hi : P * R = 1 := hp.unit.mul_inv
  have hn : ‖R * (P-Q)‖ < 1 :=
    (norm_mul_le ..).trans_lt ((mul_le_mul_of_nonneg_right
      (inverse_bound hp hC hb) (norm_nonneg _)).trans_lt hq)
  have hu : IsUnit (1 - R * (P-Q)) := (Units.oneSub _ hn).isUnit
  have hh := hp.mul hu
  rwa [mul_sub,mul_one,← mul_assoc,hi,one_mul,sub_sub_cancel] at hh

lemma method (Q : E →L[ℝ] E) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, ‖x‖ ≤ C * ‖(1 + t • Q) x‖) : IsUnit (1+Q) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C * ‖Q‖)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hh (n : ℕ) (hn' : n ≤ N) : IsUnit (1 + ((n:ℝ)/N) • Q) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht : (n:ℝ)/N ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast Nat.le_of_succ_le hn')⟩
      apply nearby (ih (Nat.le_of_succ_le hn')) hC (hb _ ht)
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,Nat.cast_succ,
        ← sub_div,show (n:ℝ)-(n+1) = -1 by ring,abs_div,abs_neg,abs_one,abs_of_pos hn]
      exact (show C * (1 / N * ‖Q‖) = C * ‖Q‖ / N by ring).trans_lt ((div_lt_one hn).mpr hN)
  simpa [hn.ne'] using hh N le_rfl

end Tangential.CylBase
