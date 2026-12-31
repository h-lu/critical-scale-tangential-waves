module
public import Proofs.Stress.Integral
public import Waves.Deformation

/-! Weighted bounds for the derivatives of a varying normalizing factor. -/
@[expose] public noncomputable section
namespace Tangential.Deformation
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Rates


/-- Each point in a section is indexed by the normal coordinate s.
Weights need only be positive where the estimate is used. -/
def JetBound (n : ℕ) (S : Set ℝ) (B f : ℝ → Line) :=
  ∀ k ≤ n, ∃ C : ℝ, 0 < C ∧ ∀ s z, z ∈ S →
    |iteratedDeriv k (f s) z| ≤ C * B s z

namespace JetBound

variable {n : ℕ} {S : Set ℝ} {B A f g : ℝ → Line}

lemma mul (hf : JetBound n S B f) (hg : JetBound n S A g)
    (df : ∀ s z, z ∈ S → ContDiffAt ℝ ∞ (f s) z)
    (dg : ∀ s z, z ∈ S → ContDiffAt ℝ ∞ (g s) z) :
    JetBound n S (fun s z => B s z * A s z) (fun s z => f s z * g s z) := by
  classical
  have get {B f} (h : JetBound n S B f) : ∀ k, ∃ C : ℝ, 0 < C ∧
      (k ≤ n → ∀ s z, z ∈ S → |iteratedDeriv k (f s) z| ≤ C * B s z) := by
    intro k
    by_cases hk : k ≤ n
    · obtain ⟨C,hC,hk'⟩ := h k hk
      exact ⟨C,hC,fun _ => hk'⟩
    exact ⟨1,one_pos,fun a => (hk a).elim⟩
  choose C hC c using get hf
  choose D hD d using get hg
  intro k hk
  let K := fun i => (k.choose i : ℝ) * C i * D (k-i)
  have hp (i) : 0 ≤ K i := by
    have := hC i
    have := hD (k-i)
    unfold K
    positivity
  refine ⟨(∑ i ∈ Finset.range (k+1), K i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hp i) one_pos,?_⟩
  intro s z hz
  have pb := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (c k hk s z hz)) (hC k)
  have pa := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (d k hk s z hz)) (hD k)
  rw [iteratedDeriv_fun_mul ((df s z hz).of_le (by simp)) ((dg s z hz).of_le (by simp))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg pb pa))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [abs_mul,abs_mul,Nat.abs_cast]
  have := hC i
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (c i (hik.trans hk) s z hz) (by positivity))
    (d (k-i) (by omega) s z hz) (abs_nonneg _) (by positivity))
  unfold K
  exact le_of_eq (by ring)

end JetBound

def invLength (N : Line) : Line := fun z => (√(N z))⁻¹

lemma invLength_smooth {N : Line} (hd : ContDiff ℝ ∞ N) {z : ℝ} (hz : 0 < N z) :
    ContDiffAt ℝ ∞ (invLength N) z :=
  (hd.contDiffAt.sqrt hz.ne').inv (Real.sqrt_pos.2 hz).ne'

lemma invLength_diff {N : Line} (hd : ContDiff ℝ ∞ N) {z : ℝ} (hz : 0 < N z) :
    deriv (invLength N) z =
      (-1/2) * (invLength N z * invLength N z * invLength N z * deriv N z) := by
  have h := (hd.differentiable (by simp) z).hasDerivAt
  have hs := (Real.sqrt_pos.2 hz).ne'
  rw [show deriv (invLength N) z = _ from ((h.sqrt hz.ne').inv hs).deriv]
  unfold invLength
  field_simp


end Tangential.Deformation

