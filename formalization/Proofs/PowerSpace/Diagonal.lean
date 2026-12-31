module
public import Proofs.PowerSpace.Project

/-! Mass-orthonormal coordinates adapted to the shifted form on each finite test space. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

structure Diagonal (m A : Form M) (E : Submodule ℝ M) (n : ℕ)
    (v : Fin n → M) (q : Fin n → ℝ) : Prop where
  mem : ∀ i, v i ∈ E
  orth : ∀ i j, i ≠ j → m (v i) (v j) = 0
  mass : ∀ x ∈ E, ∀ y ∈ E, m x y = ∑ i, m x (v i) * m y (v i)
  form : ∀ x ∈ E, ∀ y ∈ E, A x y = ∑ i, q i * m x (v i) * m y (v i)

lemma diagonal (hm : Metric m) (hA : Metric A) [FiniteDimensional ℝ M] :
    ∃ v : Fin (finrank ℝ M) → M, ∃ q, Diagonal m A ⊤ _ v q := by
  let := hm.core
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := M)
  let := InnerProductSpace.ofCore hm.core.toCore
  let T : M →ₗ[ℝ] M := (m.toDual hm.regular).symm.toLinearMap.comp A
  have ht (x y) : m (T x) y = A x y :=
    DFunLike.congr_fun ((m.toDual hm.regular).apply_symm_apply (A x)) y
  have hs : T.IsSymmetric := by
    intro x y
    change m (T x) y = m x (T y)
    rw [ht,hm.symm x,ht,hA.symm]
  let v := hs.eigenvectorBasis rfl
  let q := hs.eigenvalues rfl
  have he (x i) : m (T x) (v i) = q i * m x (v i) := by
    have hh : T (v i) = q i • v i := hs.apply_eigenvectorBasis rfl i
    change ⟪T x,v i⟫ = _
    rw [hs x,hh,real_inner_smul_right]
    rfl
  have hmass (x y : M) : m x y = ∑ i, m x (v i) * m y (v i) := by
    refine (v.sum_inner_mul_inner x y).symm.trans (Finset.sum_congr rfl ?_)
    intro i _
    exact congrArg (m x (v i) * ·) (hm.symm (v i) y)
  refine ⟨v,q,fun _ => Submodule.mem_top,fun i j hij => v.orthonormal.2 hij,
    fun x _ y _ => hmass x y,fun x _ y _ => ?_⟩
  rw [← ht,hmass]
  simp_rw [he]

lemma basis (hm : Metric m) (hA : Metric A) (E : Submodule ℝ M) [FiniteDimensional ℝ E] :
    ∃ v : Fin (finrank ℝ E) → M, ∃ q, Diagonal m A E _ v q := by
  obtain ⟨v,q,h⟩ := diagonal (hm.restrict E) (hA.restrict E)
  exact ⟨fun i => v i,q,fun i => (v i).property,h.orth,
    fun x hx y hy => h.mass ⟨x,hx⟩ Submodule.mem_top ⟨y,hy⟩ Submodule.mem_top,
    fun x hx y hy => h.form ⟨x,hx⟩ Submodule.mem_top ⟨y,hy⟩ Submodule.mem_top⟩

end Tangential.PowerSpace
