module
public import Proofs.Floquet.Order
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-! Compact resolvent and spectral ordering with multiplicity.
The index zero here corresponds to the first variational level. -/
@[expose] public noncomputable section
namespace Tangential.Floquet
open Set Filter Galerkin Module.End
open scoped InnerProductSpace Topology
variable {T : ℝ} {c : Cells} (b : Frame c T) (w : H T) (k : ℝ)

def invert : Space T ≃L[ℂ] Space T :=
  (ContinuousLinearEquiv.ofBijective (op b w k)
    (LinearMap.ker_eq_bot.mpr (bijective b w k).1)
    (LinearMap.range_eq_top.mpr (bijective b w k).2)).symm

lemma op_invert (x : Space T) : op b w k (invert b w k x) = x :=
  (invert b w k).symm_apply_apply x

def res := (R b).comp (invert b w k).toContinuousLinearMap

lemma res_symm : (res b w k).toLinearMap.IsSymmetric := by
  intro x y
  have h := green b w k (invert b w k x) (invert b w k y)
  rw [op_invert,op_invert] at h
  exact h.symm

lemma res_compact : IsCompactOperator (res b w k) :=
  (compact_R b).comp_clm (invert b w k).toContinuousLinearMap

lemma res_inj : Function.Injective (res b w k) :=
  (inj_R b).comp (invert b w k).injective

lemma res_levels {ι : Type*} (e : HilbertBasis ι ℂ (Space T)) (ν : ι → ℂ)
    (hn : ∀ i, ν i ≠ 0)
    (he : ∀ i, HasEigenvector (res b w k : Module.End ℂ (Space T)) (ν i) (e i)) :
    ∃ (l : ι → ℝ) (X : ι → Space T), (∀ i, R b (X i) = e i) ∧
      (∀ i, op b w k (X i) = (↑(l i+offset b w) : ℂ) • e i) ∧
      (∀ i, 1 ≤ l i + offset b w) ∧ (∀ C, {i | l i ≤ C}.Finite) := by
  let X := fun i => (ν i)⁻¹ • invert b w k (e i)
  let l := fun i => (ν i).re⁻¹ - offset b w
  have hR (i : ι) : R b (X i) = e i := by
    rw [show X i = _ from rfl,map_smul]
    change (ν i)⁻¹ • res b w k (e i) = _
    rw [show res b w k (e i) = _ from (he i).apply_eq_smul,inv_smul_smul₀ (hn i)]
  have hν (i) : ((ν i).re : ℂ) = ν i :=
    Complex.conj_eq_iff_re.mp ((res_symm b w k).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector (he i)))
  have hop (i) : op b w k (X i) = (↑(l i+offset b w) : ℂ) • e i := by
    unfold X l
    rw [map_smul,op_invert,sub_add_cancel,Complex.ofReal_inv,hν]
  have hl (i) : 1 ≤ l i+offset b w := by
    have h := lower b w k (X i)
    rw [hop,hR,inner_smul_right,inner_self_eq_norm_sq_to_K,e.orthonormal.1] at h
    simpa using h
  refine ⟨l,X,hR,hop,hl,fun C => ?_⟩
  have hc := IsCompactOperator.finite_setOf_le_norm_of_orthonormal (T:=(res b w k).toLinearMap)
    (res_compact b w k) e.orthonormal (μ:=ν) (fun i => (he i).apply_eq_smul)
    (inv_pos.mpr (show 0 < |C+offset b w|+1 by positivity))
  apply hc.subset
  intro i hi
  have hp : 0 < l i + offset b w := zero_lt_one.trans_le (hl i)
  have he' : (ν i).re = (l i+offset b w)⁻¹ := by simp [l]
  have hp' : 0 < (ν i).re := he'.symm ▸ inv_pos.mpr hp
  change _ ≤ ‖ν i‖
  rw [← hν i,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',he']
  simpa only [one_div] using one_div_le_one_div_of_le hp (show l i + offset b w ≤ |C+offset b w|+1 from
    (add_le_add_left (show l i ≤ C from hi) _).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

structure Ordered where
  basis : HilbertBasis ℕ ℂ (Space T)
  level : ℕ → ℝ
  source : ℕ → Space T
  mono : Monotone level
  top : Tendsto level atTop atTop
  mass : ∀ i, R b (source i) = basis i
  equation : ∀ i, op b w k (source i) = (↑(level i+offset b w) : ℂ) • basis i
  positive : ∀ i, 1 ≤ level i + offset b w

theorem ordered : Nonempty (Ordered b w k) := by
  obtain ⟨s,e,ν,he,hn,hv⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
    (res_compact b w k) (res_symm b w k) (LinearMap.ker_eq_bot.mpr (res_inj b w k))
  obtain ⟨l,X,h₁,h₂,h₃,h₄⟩ := res_levels b w k e ν hn (by rw [he]; exact hv)
  have := infinite_index b e
  obtain ⟨p,hp,ht⟩ := enumeration l h₄
  obtain ⟨B,hB⟩ := reorder e p
  exact ⟨B,l ∘ p,X ∘ p,hp,ht,fun i => (h₁ _).trans (hB i).symm,
    fun i => by rw [hB]; exact h₂ _,fun i => h₃ _⟩

end Tangential.Floquet
