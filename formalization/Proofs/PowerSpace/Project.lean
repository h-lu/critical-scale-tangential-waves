module
public import Proofs.PowerSpace.Metric

/-! Finite mass projections for arbitrary inputs, including inputs outside a scalar trial space. -/
@[expose] public noncomputable section
namespace Tangential.PowerSpace
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Module
open scoped RealInnerProductSpace

variable {M : Type} [AddCommGroup M] [Module ℝ M] {m A : Form M}
  {E L S D : Submodule ℝ M} {a b k d r t : ℝ} {x y : M}

def Perp (m : Form M) (L : Submodule ℝ M) (x : M) := ∀ y ∈ L, m x y = 0

lemma divide_length (hm : Metric m) (hr : 0 ≤ r) (hb : m x x ≤ r * length m x) :
    length m x ≤ r := by
  rw [← hm.square, sq] at hb
  rcases (length_nonneg m x).eq_or_lt with he|he
  · exact he.symm.trans_le hr
  exact le_of_mul_le_mul_right hb he

namespace Metric
variable (h : Metric m) (L : Submodule ℝ M) [FiniteDimensional ℝ L]

def project : M →ₗ[ℝ] L :=
  ((m.restrict L).toDual (h.restrict L).regular).symm.toLinearMap.comp
    (show M →ₗ[ℝ] Module.Dual ℝ L from
    { toFun := fun x => (m x).comp L.subtype
      map_add' := by intro x y; ext; simp
      map_smul' := by intro r x; ext; simp })

def rest (x : M) : M := x - (h.project L x : M)

lemma pair (x : M) (y : L) : m (h.project L x) y = m x y :=
  DFunLike.congr_fun (((m.restrict L).toDual (h.restrict L).regular).apply_symm_apply
    ((m x).comp L.subtype)) y

lemma projected (x : M) (hy : y ∈ L) : m (h.project L x) y = m x y :=
  h.pair L x ⟨y,hy⟩

lemma perpendicular (x : M) : Perp m L (h.rest L x) := by
  intro y hy
  rw [rest,map_sub,LinearMap.sub_apply,h.projected L x hy,sub_self]

lemma split (x : M) : (h.project L x : M) + h.rest L x = x := by rw [rest,add_sub_cancel]

lemma square_sum (x : M) : m x x =
    m (h.project L x) (h.project L x) + m (h.rest L x) (h.rest L x) := by
  have hp := h.perpendicular L x _ (h.project L x).property
  have he : m (h.project L x) (h.rest L x) = 0 := (h.symm _ _).trans hp
  calc
    _ = m ((h.project L x : M) + h.rest L x) ((h.project L x : M) + h.rest L x) := by
      rw [h.split]
    _ = _ := by simp only [map_add,LinearMap.add_apply,hp,he,add_zero,zero_add]

lemma contract (x : M) : length m (h.project L x) ≤ length m x :=
  sqrt_le_sqrt (by rw [h.square_sum L x]; exact le_add_of_nonneg_right (h.nonneg _))

lemma rest_bound (x : M) : length m (h.rest L x) ≤ length m x :=
  sqrt_le_sqrt (by rw [h.square_sum L x]; exact le_add_of_nonneg_left (h.nonneg _))

lemma rest_mem (hle : L ≤ E) (hx : x ∈ E) : h.rest L x ∈ E :=
  E.sub_mem hx (hle (h.project L x).property)

lemma perp_of_zero {x : M} (hx : h.project L x = 0) : Perp m L x := by
  intro y hy
  rw [← h.projected L x hy,hx,Submodule.coe_zero,map_zero,LinearMap.zero_apply]

end Metric

end Tangential.PowerSpace
