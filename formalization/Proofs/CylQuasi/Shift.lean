module
public import Proofs.GapForm.Estimate

/-! Recovering the unshifted quadratic form on a pencil through the smooth phase field. -/
@[expose] public noncomputable section
namespace Tangential.CylQuasi
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylForm CylStrip CylPath CylColumns CylSize

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u w : Field} {C D T l : ℝ} {S : System c T M V}


variable {F G : Jet} {e : ℝ}

def pairing (T : ℝ) (M f : Field) (F : Jet) := ∫ x in slab T, M x * F.1 x * f x

lemma pair_eq (S : System c T M V) (hF : CellForm (some T) F) (hf : L2Cell (some T) f) :
    pairing T M f F = ⟪S.J F.1,S.J f⟫ := (inner S hF.l2 hf).symm

lemma add_mass (S : System c T M V) (hF : CellForm (some T) F)
    (hG : CellForm (some T) G) (t : ℝ) :
    CylForm.mass T M (F+t • G) =
      CylForm.mass T M F + 2*t*pairing T M G.1 F + t^2*CylForm.mass T M G := by
  rw [← S.J_mass (hF.add (hG.smul t)),← S.J_mass hF,← S.J_mass hG,
    pair_eq S hF hG.l2,Prod.fst_add,Prod.smul_fst,S.J_add hF.l2 (hG.l2.const_smul t),
    S.J_scale hG.l2,GapForm.mass_expansion]

lemma add_B (S : System c T M V) (hF : CellForm (some T) F)
    (hG : CellForm (some T) G) (t : ℝ) :
    S.B (F+t • G) (F+t • G) = S.B F F + 2*t*S.B F G + t^2*S.B G G := by
  have ht := hG.smul t
  rw [S.add hF ht (hF.add ht),S.comm F,S.add hF ht hF,S.comm (t • G) (F+t • G),S.add hF ht ht,
    S.scale,S.scale,S.comm F (t • G),S.comm G (t • G),S.scale,S.scale,S.comm G F]
  ring

namespace SmallSource
variable (H : SmallSource S f u e)
include H

lemma domain : CellForm (some T) (jet f) := (H.2.2.1.strong H.2.1).form

lemma action (hF : CellForm (some T) F) :
    S.B F (jet f) = ⟪S.J F.1,S.J (M⁻¹*u)⟫ + S.offset * pairing T M f F := by
  have hs := H.2.2.1
  rw [S.weak hF (hs.strong H.2.1) hs.applied,hs.eq,pair_comm,pair_add hs.force
    ((S.den_l2 hs.m).const_smul _) hF.l2,pair_smul,real_inner_comm,
    inner S (S.rev_l2 hs.force) hF.l2,recover S,pair_eq S hF hs.m,
    real_inner_comm,inner S hs.m hF.l2]

lemma expand (hF : CellForm (some T) F) (t : ℝ) :
    CylForm.form T M V (F+t • jet f) = CylForm.form T M V F + 2*t*⟪S.J F.1,S.J (M⁻¹*u)⟫ +
      t^2 * ⟪S.J f,S.J (M⁻¹*u)⟫ := by
  have hm : pairing T M f (jet f) = CylForm.mass T M (jet f) := by
    rw [pair_eq S H.domain H.2.2.1.m,← S.J_mass H.domain,jet,real_inner_self_eq_norm_sq]
  have he := add_B S hF H.domain t
  rw [S.self (hF.add (H.domain.smul t)),S.self hF,add_mass S hF H.domain,
    H.action hF,H.action H.domain,hm] at he
  change _ + S.offset * (_ + 2 * t * pairing T M f F + _) =
    _ + _ + t ^ 2 * (⟪S.J f,S.J (M⁻¹*u)⟫ + _) at he
  linarith only [he]

end SmallSource

end Tangential.CylQuasi
