module
public import Proofs.CylSpectrum.Basis

/-! Equivalence between graph eigenvectors and the entire classical eigenspace. -/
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

lemma from_mode (h : mode T M V l f) :
    ∃ x : H T, d.Equation x l ∧ (d.frame.B x:Field) = f := by
  obtain ⟨hne,hp,hf,hi,he⟩ := h
  let y : H T := hi.toLp f
  let x := d.inv ((l+d.offset) • Wall.mult d.den y)
  have hx : d.op x = (l+d.offset) • Wall.mult d.den y := d.op_inv _
  have ht : d.L f = (l+d.offset) • (M*f) := funext fun p =>
    ((d.point f p).mp (he p)).trans (mul_assoc _ _ _)
  have hm : ⇑y =ᵐ[volume.restrict (region (some T))] f := hi.coeFn_toLp
  have hr : ⇑(d.op x) =ᵐ[volume.restrict (region (some T))] d.L f := by
    rw [hx,ht]
    exact (Lp.coeFn_smul ..).trans ((d.den_ae hm).const_smul _)
  have hb := d.value hf hp hi hr
  refine ⟨x,?_,hb⟩
  have hj := d.frame.R_ae x
  rw [hb] at hj
  have hy : d.frame.R x = y := Lp.ext (hj.trans hm.symm)
  rw [Equation,embed,ContinuousLinearMap.comp_apply,d.WW,hy,hx]

lemma sum_eigen {ι : Type*} (s : Finset ι) (z : ι → ℝ) {X : ι → H T}
    (h : ∀ i ∈ s, d.Equation (X i) a) : d.Equation (∑ i ∈ s, z i • X i) a := by
  rw [Equation,map_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,map_smul,show d.op (X i) = _ from h i hi,smul_comm]

namespace Resolution
variable {d : System c T M V} (r : d.Resolution)

def vec (i : ℕ) : Field := d.frame.B (r.source i)
def coef (f : Field) (i : ℕ) := ⟪r.basis i,d.J f⟫

lemma J_vec (i : ℕ) : d.J (r.vec i) = r.basis i := (d.J_embed _).trans (r.mass i)
lemma smooth (i : ℕ) : Smooth T (r.vec i) := (d.solve (r.eq i)).smooth
lemma domain (i : ℕ) : CellForm (some T) (jet (r.vec i)) := (d.strong (r.smooth i)).form
lemma l2 (i : ℕ) : L2Cell (some T) (r.vec i) := (r.domain i).l2
lemma eigen (i : ℕ) : mode T M V (r.l i) (r.vec i) :=
  d.equation_mode (r.eq i) (by rw [r.mass]; exact r.basis.orthonormal.ne_zero i)

lemma pair (i : ℕ) (hF : CellForm (some T) F) :
    d.B (jet (r.vec i)) F = (r.l i+d.offset) * r.coef F.1 i := by
  rw [vec,d.weak_eigen (r.eq i) hF,r.mass,coef]

lemma vanish (h : mode T M V a f) (ho : ∀ i, r.l i = a → r.coef f i = 0) : False := by
  obtain ⟨x,hx,rfl⟩ := d.from_mode h
  have he (i : ℕ) : ⟪r.basis i,d.J (d.frame.B x)⟫ = 0 := by
    by_cases hi : r.l i = a
    · exact ho i hi
    have hb := r.pair i (d.strong (d.solve hx).smooth).form
    rw [d.comm,d.weak_eigen hx (r.domain i),jet,r.J_vec,real_inner_comm,coef,jet,d.J_embed] at hb
    have hz : (a-r.l i)*⟪r.basis i,d.embed x⟫ = 0 := by linear_combination hb
    rw [d.J_embed]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hi))
  have ht := r.basis.hasSum_repr (d.J (d.frame.B x))
  simp only [HilbertBasis.repr_apply_apply,he,zero_smul] at ht
  exact d.J_ne h.2.2.1.continuous h.2.1 h.2.2.2.1 h.1 (ht.unique hasSum_zero)

end Resolution
end System

end Tangential.CylForm
