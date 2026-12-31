module
public import Proofs.CylSpectrum.Mass
public import Proofs.Floquet.Basis
public import Proofs.Levels.Basis
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-! Compactness, symmetry and the inverse eigenvalue equation. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l r : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System
variable (d : System c T M V)

def res := d.W.comp (d.frame.R.comp (d.inv.comp d.W))
def embed := d.W.comp d.frame.R

lemma resolvent (x : H T) : d.res x = d.W (d.frame.R (d.inv (d.W x))) := rfl
lemma res_symm : d.res.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪d.res x,y⟫ = ⟪x,d.res y⟫
  rw [d.resolvent,d.resolvent,d.W_symm,← d.W_symm x]
  simpa only [d.op_inv] using d.symm (d.inv (d.W x)) (d.inv (d.W y))

lemma res_compact : IsCompactOperator d.res :=
  (d.frame.compact_R.comp_clm (d.inv.comp d.W)).clm_comp d.W

lemma res_inj : Function.Injective d.res := by
  intro x y h
  have he := d.frame.R_injective (d.W_inj h)
  change d.inv (d.W x) = d.inv (d.W y) at he
  apply d.W_inj
  simpa only [d.op_inv] using congrArg d.op he

lemma res_pos (x : H T) : 0 ≤ ⟪d.res x,x⟫ := by
  rw [d.resolvent,d.W_symm]
  simpa only [d.op_inv] using d.positive_graph (d.inv (d.W x))

def Equation (x : H T) (l : ℝ) := d.op x = (l+d.offset) • d.W (d.embed x)

include d in
lemma infinite {ι : Type*} (e : HilbertBasis ι ℝ (H T)) : Infinite ι := by
  classical
  obtain ⟨B,_⟩ := d.frame.basis.hilbert
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis e.toOrthonormalBasis.toBasis
  have := B.orthonormal.linearIndependent.finite
  exact _root_.not_finite Index

open Module.End in
lemma res_levels {ι : Type*} (e : HilbertBasis ι ℝ (H T)) (ν : ι → ℝ)
    (hn : ∀ i, ν i ≠ 0)
    (he : ∀ i, HasEigenvector (d.res : Module.End ℝ (H T)) (ν i) (e i)) :
    ∃ (l : ι → ℝ) (X : ι → H T), (∀ i, d.embed (X i) = e i) ∧
      (∀ i, d.Equation (X i) (l i)) ∧ (∀ C, {i | l i ≤ C}.Finite) := by
  let X := fun i => (ν i)⁻¹ • d.inv (d.W (e i))
  let l := fun i => (ν i)⁻¹ - d.offset
  have hs (i) : d.res (e i) = ν i • e i := (he i).apply_eq_smul
  have hR (i) : d.embed (X i) = e i := by
    rw [show X i = _ from rfl,map_smul]
    change (ν i)⁻¹ • d.res (e i) = _
    rw [hs,inv_smul_smul₀ (hn i)]
  have hop (i) : d.Equation (X i) (l i) := by
    rw [Equation,hR]
    unfold X l
    rw [map_smul,d.op_inv,sub_add_cancel]
  have hp (i) : 0 < ν i := by
    have h := d.res_pos (e i)
    rw [hs,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1,one_pow,mul_one] at h
    exact h.lt_of_ne (hn i).symm
  refine ⟨l,X,hR,hop,fun C => ?_⟩
  have hc := IsCompactOperator.finite_setOf_le_norm_of_orthonormal (T:=d.res.toLinearMap)
    d.res_compact e.orthonormal (μ:=ν) hs (inv_pos.mpr (show 0 < |C+d.offset|+1 by positivity))
  apply hc.subset
  intro i hi
  change _ ≤ ‖ν i‖
  rw [Real.norm_eq_abs,abs_of_pos (hp i)]
  have hh : (ν i)⁻¹ ≤ C+d.offset := sub_le_iff_le_add.mp hi
  exact (inv_le_comm₀ (by positivity) (hp i)).mpr
    (hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

end System

end Tangential.CylForm
