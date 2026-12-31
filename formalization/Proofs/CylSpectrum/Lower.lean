module
public import Proofs.CylSpectrum.Mode

/-! Bessel's inequality for the shifted energy and the variational lower bound. -/
@[expose] public noncomputable section
namespace Tangential.CylForm
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Galerkin CylStrip
open scoped RealInnerProductSpace

variable {c : Cells} {T a l : ℝ} {f u v w M V : Field} {x y z : H T}
  {i j : ℕ} {p : Pt} {F G : Jet}

namespace System.Resolution
variable {d : System c T M V} (r : d.Resolution) {ι : Type*} {k : ι → ℕ}

def combine (k : ι → ℕ) (s : Finset ι) (z : ι → ℝ) :=
  ∑ i ∈ s, z i • jet (r.vec (k i))

lemma domain_sum (k : ι → ℕ) (s : Finset ι) (z : ι → ℝ) :
    CellForm (some T) (r.combine k s z) :=
  CellForm.sum (t:=some T) (f:=0) ⟨d.frame.pos,rfl⟩ s (fun i _ => (r.domain (k i)).smul (z i))

lemma J_sum (k : ι → ℕ) (s : Finset ι) (z : ι → ℝ) :
    d.J (r.combine k s z).1 = ∑ i ∈ s, z i • r.basis (k i) := by
  simp only [combine,fst_jet_sum,Prod.smul_fst,jet]
  rw [d.J_sum s (fun i _ => (r.l2 _).const_smul _)]
  exact Finset.sum_congr rfl fun i _ => by rw [d.J_scale (r.l2 _),r.J_vec]

lemma coef_combine (hk : Function.Injective k) {s : Finset ι} (z : ι → ℝ)
    {i : ι} (hi : i ∈ s) : r.coef (r.combine k s z).1 (k i) = z i := by
  classical
  simp only [coef,r.J_sum,inner_sum,real_inner_smul_right,
    orthonormal_iff_ite.mp r.basis.orthonormal,hk.eq_iff]
  simp [hi]

lemma energy_sum (k : ι → ℕ) (s : Finset ι) (z : ι → ℝ) (hF : CellForm (some T) F) :
    d.B (r.combine k s z) F = ∑ i ∈ s, z i * ((r.l (k i)+d.offset)*r.coef F.1 (k i)) := by
  rw [combine,d.sum s (fun i _ => (r.domain (k i)).smul (z i)) hF]
  simp only [d.scale,r.pair _ hF]

lemma partial_bound (hF : CellForm (some T) F) (s : Finset ℕ) :
    ∑ i ∈ s, (r.l i+d.offset)*r.coef F.1 i ^ 2 ≤ d.B F F := by
  let U := r.combine id s (r.coef F.1)
  have hU : CellForm (some T) U := r.domain_sum ..
  have hG := hF.sub hU
  have ho : d.B U (F-U) = 0 := by
    rw [show U = _ from rfl,r.energy_sum _ _ _ hG]
    apply Finset.sum_eq_zero
    intro i hi
    have hc : r.coef U.1 i = r.coef F.1 i := r.coef_combine Function.injective_id _ hi
    have hz : r.coef (F-U).1 i = 0 := by
      simp only [coef,Prod.fst_sub,d.J_sub hF.l2 hU.l2,inner_sub_right] at hc ⊢
      exact sub_eq_zero.mpr hc.symm
    simp only [id_eq,hz,mul_zero]
  have hl := d.nonneg (F-U)
  have he : d.B U F ≤ d.B F F := by
    rw [d.sub hF hU hG,ho,sub_zero,d.comm F,d.sub hF hU hF] at hl
    exact sub_nonneg.mp hl
  apply le_trans _ he
  rw [show U = _ from rfl,r.energy_sum _ _ _ hF]
  exact Finset.sum_le_sum fun i _ => le_of_eq (by simp only [id_eq];ring)

lemma lower (hF : CellForm (some T) F) (ho : ∀ i, r.l i < a → r.coef F.1 i = 0) :
    a * CylForm.mass T M F ≤ form T M V F := by
  suffices (a+d.offset)*‖d.J F.1‖ ^ 2 ≤ d.B F F by
    rw [d.self hF,d.J_mass hF,add_mul] at this
    exact le_of_add_le_add_right this
  rw [← real_inner_self_eq_norm_sq]
  apply le_of_tendsto ((r.basis.hasSum_inner_mul_inner (d.J F.1) (d.J F.1)).mul_left
    (a + d.offset))
  apply Eventually.of_forall
  intro s
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (r.partial_bound hF s)
  rw [real_inner_comm (r.basis i) (d.J F.1)]
  change (a+d.offset)*(r.coef F.1 i * r.coef F.1 i) ≤ _
  rw [← sq]
  rcases le_or_gt a (r.l i) with hl | hl
  · exact mul_le_mul_of_nonneg_right (add_le_add_left hl _) (sq_nonneg _)
  simp [ho i hl]

end System.Resolution

end Tangential.CylForm
