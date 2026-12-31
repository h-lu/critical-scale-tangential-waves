module
public import Proofs.CylQuasi.Mass

/-! Testing finite-energy eigenvectors against a smooth inhomogeneous solution. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


variable {r : S.Resolution}

structure Source (S : System c T M V) (f u : Field) : Prop where
  regular : ContDiff ℝ 2 f
  per : Period f T
  m : L2Cell (some T) f
  force : L2Cell (some T) u
  eq : S.L f = u + S.offset • (M*f)

namespace Source
variable (e : Source S f u)
include e

lemma applied : L2Cell (some T) (S.L f) := by
  rw [e.eq]
  exact e.force.add ((S.den_l2 e.m).const_smul _)

lemma graph : ∃ x : Galerkin.H T, (S.frame.B x:Field) = f ∧
    ⇑(S.op x) =ᵐ[volume.restrict (region (some T))] S.L f := by
  let y := e.applied.toLp (S.L f)
  have he : ⇑(S.op (S.inv y)) =ᵐ[volume.restrict (region (some T))] S.L f := by
    rw [S.op_inv]
    exact e.applied.coeFn_toLp
  exact ⟨_,S.value e.regular e.per e.m he,he⟩

lemma strong (hf : Smooth T f) : Galerkin.Strong c.upper T f := by
  obtain ⟨x,hx,_⟩ := e.graph
  rw [← hx] at hf ⊢
  exact S.strong hf

lemma test (r : S.Resolution) (i : ℕ) :
    pair (some T) u (r.vec i) = r.l i * r.coef f i := by
  have h := S.green e.regular (r.eigen i).2.2.1 ⟨S.frame.pos,e.per⟩
    ⟨S.frame.pos,(r.smooth i).per⟩ e.m (r.domain i) e.applied (image r i)
  rw [im,e.eq,pair_smul_right,pair_add e.force ((S.den_l2 e.m).const_smul _) (r.l2 i),
    pair_smul,pair_comm _ f,← inner S (r.l2 i) e.m,← inner S e.m (r.l2 i),
    real_inner_comm (S.J (r.vec i)),r.J_vec] at h
  rw [System.Resolution.coef]
  linarith only [h]

lemma coeff (r : S.Resolution) (i : ℕ) :
    r.coef (M⁻¹*u) i = r.l i * r.coef f i := by
  rw [← e.test r i,System.Resolution.coef,real_inner_comm,← r.J_vec i,
    inner S (S.rev_l2 e.force) (r.l2 i),recover S]

lemma gap (r : S.Resolution) (h : ∀ i, r.coef f i ≠ 0 → |a| ≤ |r.l i|) :
    a^2 * ‖S.J f‖^2 ≤ ‖S.J (M⁻¹*u)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ ((r.basis.hasSum_inner_mul_inner (S.J f) _).mul_left (a^2))
    (r.basis.hasSum_inner_mul_inner (S.J (M⁻¹*u)) _)
  intro i
  rw [real_inner_comm (r.basis i) (S.J f),real_inner_comm (r.basis i) (S.J (M⁻¹*u)),← sq,← sq]
  change a^2 * r.coef f i ^ 2 ≤ r.coef (M⁻¹*u) i ^ 2
  rw [e.coeff r,mul_pow]
  by_cases he : r.coef f i = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h i he)) (sq_nonneg _)

lemma exists_near (r : S.Resolution) (ha : 0 < a) (hm : ∀ x, 1/2 ≤ M x)
    (h : 4 * sqMass (slab T) u < a^2 * sqMass (slab T) f) :
    ∃ i, |r.l i| < a ∧ r.coef f i ≠ 0 := by
  by_contra! hn
  have hh : ∀ i, r.coef f i ≠ 0 → |a| ≤ |r.l i| := by
    intro i hi
    rw [abs_of_pos ha]
    exact le_of_not_gt fun hp => hi (hn i hp)
  have hb := (e.gap r hh).trans (upper S hm e.force)
  linarith only [h,hb,mul_le_mul_of_nonneg_left (lower S hm e.m) (sq_nonneg a)]

end Source

end Tangential.CylQuasi
