module
public import Proofs.PowerSpace.Decay

/-! A moment bound and scalar trial directions suffice to obtain a uniform comparison on every finite span. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

variable {S₀ : Submodule ℝ M} {c g : ℝ}

def Rank (m A : Form M) (S₀ : Submodule ℝ M) (a c : ℝ) :=
  ∀ E : Submodule ℝ M, FiniteDimensional ℝ E → ∃ D : Submodule ℝ M,
    FiniteDimensional ℝ D ∧ D ≤ S₀ ∧ (∀ x ∈ D, A x x ≤ c * m x x) ∧
    ∀ L : Submodule ℝ M, L ≤ E ⊔ D → (∀ x ∈ L, A x x ≤ a * m x x) →
      finrank ℝ L ≤ finrank ℝ D

def Ready (m A : Form M) (k d : ℝ) (S₀ : Submodule ℝ M) :=
  ∃ a b r, Prepared m A k d a b r S₀

lemma ranked (hm : Metric m) (hA : Metric A) (hd : ∀ x, m x x ≤ A x x)
    (hk : 0 < k) (ha : k < a) (hb : b < a) (hc : c < b) (hp : 0 < b) (ht : b < d)
    (hr : Rank m A S₀ a c) : Ready m A k d S₀ := by
  refine ⟨a,b,√(a/(a-b)),hm,hA,hd,hk,ha,hp,ht,sqrt_nonneg _,?_⟩
  intro E₀ D₀ hE hD hs₀
  obtain ⟨T,hT,hT₁,hT₂,hT₃⟩ := hr (E₀ ⊔ D₀) inferInstance
  let E := (E₀ ⊔ D₀) ⊔ T
  let S := D₀ ⊔ T
  obtain ⟨L,p⟩ := cut hm hA E a
  obtain ⟨D,q⟩ := cut hm hA S b
  have hs : S ≤ E := sup_le_sup_right le_sup_right _
  refine ⟨E,S,L,D,inferInstance,le_sup_left.trans le_sup_left,le_sup_left,hs,
    sup_le hs₀ hT₁,p,q,angle hm hA p q hs (hk.trans ha) hb ?_⟩
  let := q.finite
  exact (hT₃ _ p.sub p.low).trans (LinearMap.finrank_le_finrank_of_injective
    (compare_rank hm q le_sup_right hT₂ hc))

lemma moment_rank {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (hm : Metric m) (h : L ≤ E) (ha : a < g) (hl : ∀ x ∈ L, A x x ≤ a * m x x)
    (F : M →ₗ[ℝ] N) (hf : ∀ x ∈ E, F x = 0 → g * m x x ≤ A x x) :
    finrank ℝ L ≤ finrank ℝ N := by
  refine LinearMap.finrank_le_finrank_of_injective (f:=F.comp L.subtype) (inject ?_)
  intro x hx
  by_contra he
  have hp : 0 < m x x := hm.positive (fun h => he (Subtype.ext h))
  exact (mul_lt_mul_of_pos_right ha hp).not_ge ((hf x (h x.property) hx).trans (hl x x.property))

end Tangential.PowerSpace
