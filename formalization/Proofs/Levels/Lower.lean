module
public import Proofs.Levels.Mode

@[expose] public noncomputable section
namespace Tangential.Wall.System.Resolution
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {h a : ℝ} {u : Field} {b : System g h u} (r : b.Resolution)
  {x : graph g.Ω} {ι : Type*} {j : ι → ℕ}


def coef (x : graph g.Ω) (i : ℕ) := ⟪r.basis i,J g.Ω x⟫
def combine (j : ι → ℕ) (s : Finset ι) (z : ι → ℝ) := ∑ i ∈ s, z i • r.vec (j i)

lemma coef_combine (hj : Function.Injective j) {s : Finset ι} (z : ι → ℝ)
    {i : ι} (hi : i ∈ s) : r.coef (r.combine j s z) (j i) = z i := by
  classical
  simp only [coef,combine,map_sum,map_smul,r.mass,inner_sum,real_inner_smul_right,
    orthonormal_iff_ite.mp r.basis.orthonormal,hj.eq_iff]
  simp [hi]

lemma pair (i : ℕ) (x : graph g.Ω) :
    b.B (r.vec i) x = (r.l i+b.offset) * r.coef x i := by
  rw [r.eigen,r.mass,coef]

lemma energy_sum (j : ι → ℕ) (s : Finset ι) (z : ι → ℝ) (x : graph g.Ω) :
    b.B (r.combine j s z) x = ∑ i ∈ s, z i * ((r.l (j i)+b.offset)*r.coef x (j i)) := by
  simp only [combine,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,r.pair]

lemma partial_bound (x : graph g.Ω) (s : Finset ℕ) :
    ∑ i ∈ s, (r.l i+b.offset)*r.coef x i ^ 2 ≤ b.B x x := by
  classical
  let v := r.combine id s (r.coef x)
  have ho : b.B v (x-v) = 0 := by
    rw [show v = _ from rfl,r.energy_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hc : r.coef v i = r.coef x i := r.coef_combine Function.injective_id _ hi
    have hz : r.coef (x-v) i = 0 := by
      simp only [coef,map_sub,inner_sub_right] at hc ⊢
      exact sub_eq_zero.mpr hc.symm
    simp [hz]
  obtain ⟨C,hC,hB⟩ := b.coercive
  have hl := (show 0 ≤ C * ‖x-v‖ * ‖x-v‖ by positivity).trans (hB (x-v))
  have he : b.B v x ≤ b.B x x := by
    rw [map_sub,b.symm (x-v) v,ho,sub_zero,b.symm (x-v) x,map_sub,b.symm x v] at hl
    exact sub_nonneg.mp hl
  apply le_trans _ he
  rw [show v = _ from rfl,r.energy_sum]
  exact Finset.sum_le_sum fun i _ => le_of_eq (by simp only [id_eq];ring)

lemma lower (x : graph g.Ω) (ho : ∀ i, r.l i < a → r.coef x i = 0) :
    (a + b.offset)*‖J g.Ω x‖^2 ≤ b.B x x := by
  rw [← real_inner_self_eq_norm_sq]
  apply le_of_tendsto ((r.basis.hasSum_inner_mul_inner (J g.Ω x) (J g.Ω x)).mul_left
    (a + b.offset))
  apply Eventually.of_forall
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (r.partial_bound x s)
  rw [real_inner_comm (r.basis i) (J g.Ω x)]
  change (a+b.offset)*(r.coef x i * r.coef x i) ≤ _
  rw [← sq]
  rcases le_or_gt a (r.l i) with hl | hl
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hl _) (sq_nonneg _)
  simp [ho i hl]

end Tangential.Wall.System.Resolution
