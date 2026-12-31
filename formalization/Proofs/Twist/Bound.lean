module
public import Proofs.Floquet.Spectrum

/-! Finite expansion and boundedness of every classical L² mode. -/
public noncomputable section
namespace Tangential.Floquet.Resolution
open Filter Set
open scoped InnerProductSpace ContDiff
variable {T β a : ℝ} {v : CField} {U : Field} (r : Resolution T β U)

lemma finite_eq (a : ℝ) : {i | r.l i = a}.Finite :=
  (r.finite_le a).subset fun i (hi : r.l i = a) => hi.le

lemma expansion (h : TwistEquation T β U a v) :
    ∃ z : ℕ → ℂ, v = ∑ i ∈ (r.finite_eq a).toFinset, z i • r.v i := by
  obtain ⟨x,hx⟩ := represented r.k h.2.2.2.1
  let s := (r.finite_eq a).toFinset
  let z := r.coef x
  let u := ∑ i ∈ s, z i • r.v i
  have hm (i : ℕ) : i ∈ s ↔ r.l i = a := Set.Finite.mem_toFinset _
  have he : TwistEquation T β U a u := TwistEquation.sum _ (fun i hi => by
    rw [← (hm i).mp hi]
    exact (r.mode i).1.smul _)
  have hy : Rep r.k (r.vecSum id s z) u := Rep.sum _ (fun i _ => (r.rep i).smul _)
  have hv := hx.sub hy
  have hh : x - r.vecSum id s z = 0 := by
    apply r.coef_zero
    intro i
    rw [coef,inner_sub_right]
    by_cases hi : i ∈ s
    · exact sub_eq_zero.mpr (r.coef_sum Function.injective_id z hi).symm
    have h1 := (r.mode i).1.orthogonal h r.pos r.matched (mt (hm i).mpr hi) (r.rep _) hx
    have h2 := r.off_sum (j:=id) (s:=s) (m:=i) z (fun j hj hj' => hi (hj'.symm ▸ hj))
    exact sub_eq_zero.mpr (h1.trans h2.symm)
  rw [hh] at hv
  exact ⟨z,sub_eq_zero.mp (hv.vanish r.pos (h.2.1.sub he.2.1)
    (h.1.continuous.sub he.1.continuous))⟩

include r in
lemma bounded (h : TwistEquation T β U a v) : ∃ B, ∀ p, ‖v p‖ ≤ B := by
  obtain ⟨z,rfl⟩ := r.expansion h
  choose B hB using r.bound
  refine ⟨∑ i ∈ (r.finite_eq a).toFinset, ‖z i‖*B i,fun p => ?_⟩
  rw [Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _))

end Tangential.Floquet.Resolution
