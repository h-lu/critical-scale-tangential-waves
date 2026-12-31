module
public import Proofs.RayMin.Minimum

/-! An orthonormal family of eigenvectors, with its remaining lower bound. -/
@[expose] public noncomputable section
namespace Tangential.RayMin
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {J : E →L[ℝ] F} {x : E} {a : ℝ} {n d : ℕ}

variable {X : Fin n → E} {l : Fin n → ℝ}


def rest (J : E →L[ℝ] F) (X : Fin n → E) : Submodule ℝ E :=
  ⨅ i, ((innerSL ℝ (J (X i))).comp J).ker

lemma mem : x ∈ rest J X ↔ ∀ i, ⟪J (X i),J x⟫ = 0 := by
  simp [rest,Submodule.mem_iInf]

lemma closed (J : E →L[ℝ] F) (X : Fin n → E) : IsClosed (rest J X : Set E) := by
  rw [rest,Submodule.coe_iInf]
  exact isClosed_iInter fun _ => isClosed_ker _

structure Frame (B : E →L[ℝ] E →L[ℝ] ℝ) (J : E →L[ℝ] F)
    (X : Fin n → E) (l : Fin n → ℝ) : Prop where
  pair : ∀ i j, ⟪J (X i),J (X j)⟫ = if i = j then 1 else 0
  eigen : ∀ i, Eigen B J (X i) (l i)
  bound : ∀ x ∈ rest J X, ∀ i, l i * ‖J x‖^2 ≤ B x x

def part (X : Fin n → E) (z : Fin n → ℝ) := ∑ i, z i • X i

variable (p : Frame B J X l)
include p

lemma Frame.coef (z : Fin n → ℝ) (i : Fin n) :
    ⟪J (X i),J (part X z)⟫ = z i := by
  simp [part,map_sum,map_smul,inner_sum,real_inner_smul_right,p.pair]

lemma Frame.mass (z : Fin n → ℝ) :
    ‖J (part X z)‖^2 = ∑ i, z i ^ 2 := by
  have he : ∀ v, ⟪J (part X z),J v⟫ = ∑ i, z i * ⟪J (X i),J v⟫ :=
    fun v => by simp only [part,map_sum,map_smul,sum_inner,real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq,he]
  simp only [p.coef,sq]

lemma Frame.energy (z : Fin n → ℝ) :
    B (part X z) (part X z) = ∑ i, l i * z i ^ 2 := by
  have he (v) : B (part X z) v = ∑ i, z i * B (X i) v := by
    simp only [part,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  rw [he]
  exact Finset.sum_congr rfl fun i _ => by rw [p.eigen i,p.coef];ring

lemma Frame.remove (v : E) :
    v - part X (fun i => ⟪J (X i),J v⟫) ∈ rest J X := by
  rw [mem]
  intro i
  rw [map_sub,inner_sub_right,p.coef,sub_self]

end Tangential.RayMin
