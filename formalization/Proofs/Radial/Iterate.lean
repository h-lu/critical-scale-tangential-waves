module
public import Proofs.Radial.Calculus

/-! Iterated commutators and signed product estimates. The latter use
the two branches of the Leibniz rule without a binomial expansion. -/
public noncomputable section
namespace Tangential
open Set
variable {f g : Field} {x : Pt}

namespace Axial
variable (h : Axial f) (k : Axial g)
include h

lemma iter_smul (a : ℝ) (n : ℕ) : radial^[n] (a • f) = a • radial^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      radial_smul (h.iter n)]

lemma iter_neg (n : ℕ) : radial^[n] (-f) = -radial^[n] f := by
  simpa using h.iter_smul (-1) n

lemma iter_dy (n : ℕ) : radial^[n] (Tangential.dy f) = Tangential.dy (radial^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      radial_dy (h.iter n)]

include k
lemma iter_add (n : ℕ) : radial^[n] (f+g) = radial^[n] f + radial^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih,radial_add (h.iter n) (k.iter n)]

lemma iter_sub (n : ℕ) : radial^[n] (f-g) = radial^[n] f - radial^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih,radial_sub (h.iter n) (k.iter n)]

omit k in
lemma iter_lap (n : ℕ) : radial^[n] (lap f) =
    lap (radial^[n] f) - (2*n:ℝ) • radial (radial^[n] f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,radial_sub (h.iter n).laplacian
      ((h.iter n).next.smul _),radial_lap (h.iter n),radial_smul (h.iter n).next,
      Function.iterate_succ_apply',Nat.cast_succ]
    ext x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring

lemma prod_succ (n : ℕ) : radial^[n+1] (f*g) =
    radial^[n] (radial f*g) + radial^[n] (f*radial g) := by
  rw [Function.iterate_succ_apply,radial_mul h k,(h.next.mul k).iter_add (h.mul k.next)]

lemma prod_nonneg {n : ℕ} (hf : ∀ i ≤ n, 0 ≤ radial^[i] f x)
    (hg : ∀ i ≤ n, 0 ≤ radial^[i] g x) : 0 ≤ radial^[n] (f*g) x := by
  induction n generalizing f g with
  | zero => exact mul_nonneg (hf 0 le_rfl) (hg 0 le_rfl)
  | succ n ih =>
    rw [h.prod_succ k,Pi.add_apply]
    exact add_nonneg (ih h.next k (fun i hi => by
      simpa only [Function.iterate_succ_apply] using hf (i+1) (by omega))
      (fun i hi => hg i (by omega))) (ih h k.next (fun i hi => hf i (by omega))
      (fun i hi => by simpa only [Function.iterate_succ_apply] using hg (i+1) (by omega)))

lemma prod_left {n : ℕ} (hf : ∀ i < n, 0 ≤ radial^[i] f x)
    (hg : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ radial^[i] g x) :
    radial^[n] f x * g x ≤ radial^[n] (f*g) x := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [h.prod_succ k,Pi.add_apply,Function.iterate_succ_apply]
    refine le_add_of_le_of_nonneg (ih h.next ?_ (fun i hi hj => hg i hi (by omega)))
      (h.prod_nonneg k.next (fun i hi => hf i (by omega)) ?_)
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hf (i+1) (by omega)
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hg (i+1) (by omega) (by omega)

lemma prod_both {n : ℕ} (hn : 0 < n) (hf : ∀ i, 1 ≤ i → i < n → 0 ≤ radial^[i] f x)
    (hg : ∀ i, 1 ≤ i → i < n → 0 ≤ radial^[i] g x) :
    radial^[n] f x * g x + radial^[n] g x * f x ≤ radial^[n] (f*g) x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [h.prod_succ k,Pi.add_apply,Function.iterate_succ_apply,
      Function.iterate_succ_apply,mul_comm f (radial g)]
    apply add_le_add
    · exact h.next.prod_left k (fun i hi => by
        simpa only [Function.iterate_succ_apply] using hf (i+1) (by omega) (by omega))
        (fun i hi hj => hg i hi (by omega))
    · exact k.next.prod_left h (fun i hi => by
        simpa only [Function.iterate_succ_apply] using hg (i+1) (by omega) (by omega))
        (fun i hi hj => hf i hi (by omega))

end Axial

lemma radial_fst_higher (n : ℕ) :
    radial^[n+1] (fun x : Pt => x.1^2) = (fun _ => if n = 0 then (-2:ℝ) else 0) := by
  induction n with
  | zero => exact radial_fst_sq
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,radial_constant]
    ext x; simp

end Tangential

