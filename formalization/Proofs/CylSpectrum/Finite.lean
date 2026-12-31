module
public import Proofs.CylSpectrum.Lower

/-! Exact mass and energy of finite spectral combinations. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System.Resolution
variable {d : System c T M V} (r : d.Resolution) {ι : Type*} {k : ι → ℕ}

lemma square (hk : Function.Injective k) (s : Finset ι) (z : ι → ℝ) :
    CylForm.mass T M (r.combine k s z) = ∑ i ∈ s, z i ^ 2 := by
  rw [← d.J_mass (r.domain_sum ..),← real_inner_self_eq_norm_sq]
  let U := r.combine k s z
  nth_rw 1 [r.J_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left]
  change z i * r.coef U.1 (k i) = _
  rw [r.coef_combine hk z hi,sq]

lemma energy (hk : Function.Injective k) (s : Finset ι) (z : ι → ℝ) :
    form T M V (r.combine k s z) = ∑ i ∈ s, r.l (k i)*z i^2 := by
  have he := d.self (r.domain_sum k s z)
  rw [r.energy_sum _ _ _ (r.domain_sum ..),r.square hk,Finset.mul_sum] at he
  apply add_right_cancel (b:=d.offset * ∑ i ∈ s, z i ^ 2)
  rw [Finset.mul_sum,← he,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [r.coef_combine hk z hi]
  ring

lemma positive [Fintype ι] (hk : Function.Injective k) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < CylForm.mass T M (r.combine k Finset.univ z) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [r.square hk]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma below_sum [Fintype ι] (hk : Function.Injective k) (hl : ∀ i, r.l (k i) < a)
    {z : ι → ℝ} (hz : z ≠ 0) :
    Below (CellForm (some T)) (CylForm.mass T M) (form T M V) a (r.combine k Finset.univ z) := by
  refine ⟨r.domain_sum ..,r.positive hk hz,?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [r.energy hk,r.square hk,Finset.mul_sum]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hl i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (hl i) (sq_pos_of_ne_zero hi)⟩

lemma cancel [Fintype ι] {n : ℕ} (k : ι → ℕ) (hd : Fintype.card ι < n)
    (y : Fin n → Field) (hy : ∀ i, L2Cell (some T) (y i)) :
    ∃ z : Fin n → ℝ, z ≠ 0 ∧ ∀ t, r.coef (∑ i, z i • y i) (k t) = 0 := by
  obtain ⟨z,hz,he⟩ := excess_coordinates _ hd (fun i t => r.coef (y i) (k t))
  refine ⟨z,hz,fun t => ?_⟩
  rw [coef,d.J_sum Finset.univ (fun i _ => (hy i).const_smul _)]
  simp_rw [d.J_scale (hy _),inner_sum,real_inner_smul_right]
  exact he t

end System.Resolution

end Tangential.CylForm
