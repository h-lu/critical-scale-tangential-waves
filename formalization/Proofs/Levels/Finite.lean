module
public import Proofs.Levels.Lower

@[expose] public noncomputable section
namespace Tangential.Wall.System.Resolution
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} {b : System g h u} (r : b.Resolution)
  {x : graph g.Ω} {ι : Type*} {j : ι → ℕ}


lemma square (hj : Function.Injective j) (s : Finset ι) (z : ι → ℝ) :
    ‖J g.Ω (r.combine j s z)‖^2 = ∑ i ∈ s, z i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  let x := r.combine j s z
  change ⟪J g.Ω (∑ i ∈ s, z i • r.vec (j i)),J g.Ω x⟫ = _
  simp only [map_sum,map_smul,r.mass,sum_inner,real_inner_smul_left]
  exact Finset.sum_congr rfl fun i hi => by
    change z i * r.coef x (j i) = _
    rw [r.coef_combine hj z hi,sq]

lemma energy (hj : Function.Injective j) (s : Finset ι) (z : ι → ℝ) :
    b.B (r.combine j s z) (r.combine j s z) =
      ∑ i ∈ s, (r.l (j i)+b.offset)*z i^2 := by
  rw [r.energy_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [r.coef_combine hj z hi];ring

lemma positive [Fintype ι] (hj : Function.Injective j) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < ‖J g.Ω (r.combine j Finset.univ z)‖^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [r.square hj]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma below_sum [Fintype ι] (hj : Function.Injective j) (hl : ∀ i, r.l (j i) < a)
    {z : ι → ℝ} (hz : z ≠ 0) :
    g.BelowLevel h u a (∑ i, z i • rep (r.vec (j i))) := by
  have hx : Rep (r.combine j Finset.univ z) (∑ i, z i • rep (r.vec (j i))) :=
    Rep.sum _ (fun i _ => (represents _).smul _)
  have hp := r.positive hj hz
  refine ⟨hx.form,hp.trans_eq hx.mass,?_⟩
  have ht : b.B (r.combine j Finset.univ z) (r.combine j Finset.univ z) <
      (a+b.offset) * ‖J g.Ω (r.combine j Finset.univ z)‖^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    rw [r.energy hj,r.square hj,Finset.mul_sum]
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right
      (add_le_add_left (hl i).le _) (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (add_lt_add_left (hl i) _) (sq_pos_of_ne_zero hi)⟩
  rw [b.diagonal hx,hx.mass] at ht
  unfold Geometry.mass at *
  linarith only [ht]

lemma cancel [Fintype ι] {d : ℕ} (j : ι → ℕ) (hd : Fintype.card ι < d)
    (y : Fin d → graph g.Ω) :
    ∃ z : Fin d → ℝ, z ≠ 0 ∧ ∀ t, r.coef (∑ i, z i • y i) (j t) = 0 := by
  obtain ⟨z,hz,he⟩ := excess_coordinates _ hd (fun i t => r.coef (y i) (j t))
  exact ⟨z,hz,fun t => by
    simpa only [coef,map_sum,map_smul,inner_sum,real_inner_smul_right] using he t⟩

end Tangential.Wall.System.Resolution
