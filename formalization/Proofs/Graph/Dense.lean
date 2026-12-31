module
public import Proofs.Graph.Estimate
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Identification of graph coordinates by the dense image of the
confining operator on smooth rapidly decreasing periodic fields. -/
@[expose] public noncomputable section
namespace Tangential
open Galerkin MeasureTheory Set
variable {T : ℝ} {c : Cells}

abbrev D (T : ℝ) := ↥(coreSpace T)

namespace D
lemma good (x : D T) : Core T x.val := x.property

def embed : D T →ₗ[ℝ] H T where
  toFun x := x.good.l2.toLp _
  map_add' x y := MemLp.toLp_add x.good.l2 y.good.l2
  map_smul' a x := MemLp.toLp_const_smul a x.good.l2

lemma ae (x : D T) : (embed x : Field) =ᵐ[volume.restrict (region (some T))] x.val :=
  x.good.l2.coeFn_toLp
lemma norm (x : D T) : ‖embed x‖ = N T x.val := massNorm_lp x.good.l2

def X : D T →ₗ[ℝ] D T where
  toFun x := ⟨_,x.good.first⟩
  map_add' x y := Subtype.ext (dx_add x.good.diff y.good.diff)
  map_smul' a _ := Subtype.ext (dx_smul a _)
def Y : D T →ₗ[ℝ] D T where
  toFun x := ⟨_,x.good.second⟩
  map_add' x y := Subtype.ext (dy_add x.good.diff y.good.diff)
  map_smul' a _ := Subtype.ext (dy_smul a _)
def S : D T →ₗ[ℝ] D T where
  toFun x := ⟨_,x.good.position⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

end D

namespace Galerkin.Frame
variable (b : Frame c T)

def opCore : D T →ₗ[ℝ] D T where
  toFun x := ⟨_,x.good.operator b.lines.isUpper⟩
  map_add' x y := Subtype.ext (A_add _ (c2 x.good.smooth) (c2 y.good.smooth))
  map_smul' _ _ := Subtype.ext (A_smul _ _ _)

def input := D.embed.comp b.opCore

lemma input_norm (x : D T) : ‖b.input x‖ = N T (A c.upper x.val) := D.norm _
lemma input_ae (x : D T) :
    (b.input x : Field) =ᵐ[volume.restrict (region (some T))] A c.upper x.val := D.ae _

lemma input_dense : DenseRange b.input := by
  obtain ⟨e,he⟩ := b.basis.hilbert
  have hi : Submodule.span ℝ (range e) ≤ LinearMap.range b.input := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let u : D T := ⟨b.vec i,b.core i⟩
    have hu : b.input u = b.level i • e i := by
      apply Lp.ext
      exact (b.input_ae u).trans <| Filter.EventuallyEq.trans
        (Filter.EventuallyEq.of_eq (b.op i)) ((Lp.coeFn_smul ..).trans
          (Filter.EventuallyEq.const_smul (he i) _)).symm
    have hp := (zero_lt_one.trans_le (b.one_le i)).ne'
    exact ⟨(b.level i)⁻¹ • u, by rw [map_smul,hu,inv_smul_smul₀ hp]⟩
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span).mono hi

def R := D.embed.extendOfNorm b.input

lemma base_bound (x : D T) : ‖D.embed x‖ ≤ 1 * ‖b.input x‖ := by
  rw [one_mul,D.norm,b.input_norm]
  exact (x.good.strong b.pos b.lines.isUpper).l2_bound b.lines

lemma R_input (x : D T) : b.R (b.input x) = D.embed x :=
  LinearMap.extendOfNorm_eq b.input_dense ⟨1,b.base_bound⟩ x

lemma R_bound (x : H T) : ‖b.R x‖ ≤ ‖x‖ :=
  (LinearMap.norm_extendOfNorm_apply_le b.input_dense 1 b.base_bound x).trans_eq (one_mul _)

end Galerkin.Frame
end Tangential

