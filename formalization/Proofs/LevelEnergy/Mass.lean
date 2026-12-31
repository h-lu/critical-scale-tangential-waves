module
public import Proofs.LevelEnergy.Identity
public import Proofs.LiftGap.Primitive

/-! Mass on a fixed window survives while the cutoff cost tends to zero. -/
@[expose] public noncomputable section
namespace Tangential.LevelEnergy
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingWeak MovingTest GrowingSmooth LevelMode

variable {c : Cells} {f g φ W R V : Field} {p q : Line} {a C k : ℝ}

variable (e : Frozen c W R f k q)

include e

lemma estimate : ∃ K : ℝ, ∀ p, compactLine p →
    sqMass univ (transverse p*f) ≤ K * ∫ z, p z ^ 2 := by
  obtain ⟨a,C,ha,_,hh⟩ := e.decay
  let r : Line := fun s => C^2 * exp (-(2*a)*|s|)
  have hr : Integrable r := (exp_abs_int (mul_pos two_pos ha)).const_mul _
  refine ⟨∫ s, r s,fun p hp => ?_⟩
  have hi : MemLp (transverse p*f) 2 := cut_mem (val (local_form e)) hp
  have ht := LiftGap.line_sq_int hp.1.continuous hp.2
  rw [sqMass,Measure.restrict_univ,← integral_prod_mul]
  apply integral_mono hi.integrable_sq (hr.mul_prod ht)
  intro x
  have hb : f x ^ 2 ≤ r x.1 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hh x) 2).trans_eq ?_
    rw [mul_pow,← Real.exp_nat_mul]
    unfold r
    push_cast
    ring_nf
  change (p x.2 * f x)^2 ≤ r x.1 * p x.2^2
  rw [mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

lemma survives : ∃ m : ℕ, 0 < sqMass univ (transverse (cutoff m)*f) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp e.nz
  obtain ⟨m,hm⟩ := ((cutoff_lim.2.2 x.2).eventually (lt_mem_nhds one_pos)).exists
  have ht := cutoff_compact m
  have hc : Continuous (transverse (cutoff m)*f) :=
    (ht.1.continuous.comp continuous_snd).mul (reg e).continuous
  have hi : MemLp (transverse (cutoff m)*f) 2 := cut_mem (val (local_form e)) ht
  refine ⟨m,?_⟩
  rw [sqMass,Measure.restrict_univ]
  exact integral_pos_of_integrable_nonneg_ne_zero (hc.pow 2) hi.integrable_sq
    (fun _ => sq_nonneg _) (x:=x) (pow_ne_zero _ (mul_ne_zero hm.ne' hx))

lemma compare (m : ℕ) : ∃ K : ℝ, ∀ᶠ n in atTop,
    sqMass univ (transverse (cutoff m)*f) ≤ K*sqMass univ (transverse (cutoff n)*f) := by
  obtain ⟨C,hC⟩ := cutoff_lim.2.1
  have hv : OnStrips f := val (local_form e)
  refine ⟨C^2,?_⟩
  filter_upwards [LiftGap.cutoff_same (cutoff_compact m).2] with n hn
  rw [sqMass,sqMass,Measure.restrict_univ,← integral_const_mul]
  apply integral_mono (cut_mem hv (cutoff_compact m)).integrable_sq
    ((cut_mem hv (cutoff_compact n)).integrable_sq.const_mul _)
  intro x
  have hh : cutoff m x.2 ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs (cutoff m x.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh
    (sq_nonneg ((transverse (cutoff n)*f) x)))
  simp only [Pi.mul_apply,transverse]
  rw [← mul_pow,← mul_assoc,mul_comm (cutoff m x.2) (cutoff n x.2),hn]

end Tangential.LevelEnergy
