module
public import Proofs.CylSize.Mass

/-! Norm identities in the mass coordinates for a source and its preimage. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


lemma inner (S : System c T M V) (hf : L2Cell (some T) f) (hu : L2Cell (some T) u) :
    ⟪S.J f,S.J u⟫ = pair (some T) (M*f) u := by
  rw [S.J_ae hf.coeFn_toLp,S.J_ae hu.coeFn_toLp,S.inner hf.coeFn_toLp hu.coeFn_toLp]
  rfl

lemma norm (S : System c T M V) (hf : L2Cell (some T) f) :
    ‖S.J f‖^2 = pair (some T) (M*f) f := by rw [← real_inner_self_eq_norm_sq,inner S hf hf]

lemma lower (S : System c T M V) (hm : ∀ x, 1/2 ≤ M x) (hf : L2Cell (some T) f) :
    (1/2) * sqMass (slab T) f ≤ ‖S.J f‖^2 := by
  rw [norm S hf,← show region (some T) = slab T from rfl,← pair_self,pair,pair,← integral_const_mul]
  refine integral_mono ((hf.integrable_mul hf).const_mul _) ((S.den_l2 hf).integrable_mul hf) ?_
  intro x
  dsimp only
  rw [Pi.mul_apply,mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm x) (mul_self_nonneg _)

lemma recover (S : System c T M V) (u : Field) : M * (M⁻¹*u) = u := by
  funext x
  simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ (S.pos x).ne']

lemma upper (S : System c T M V) (hm : ∀ x, 1/2 ≤ M x) (hu : L2Cell (some T) u) :
    ‖S.J (M⁻¹*u)‖^2 ≤ 2 * sqMass (slab T) u := by
  rw [norm S (S.rev_l2 hu),recover S,← show region (some T) = slab T from rfl,← pair_self,
    pair,pair,← integral_const_mul]
  refine integral_mono (hu.integrable_mul (S.rev_l2 hu)) ((hu.integrable_mul hu).const_mul _) ?_
  intro x
  dsimp only
  rw [Pi.mul_apply,Pi.inv_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (S.pos x) two_pos).mpr
    (by simpa [one_div] using hm x)) (mul_self_nonneg _)

lemma im (r : S.Resolution) (i : ℕ) :
    S.L (r.vec i) = (r.l i+S.offset) • (M*r.vec i) := S.equation_point (r.eq i)

lemma image (r : S.Resolution) (i : ℕ) : L2Cell (some T) (S.L (r.vec i)) := by
  rw [im]
  exact (S.den_l2 (r.l2 i)).const_smul _

end Tangential.CylQuasi
