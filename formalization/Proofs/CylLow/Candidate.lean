module
public import Proofs.CylLow.Absorb

/-! Bounds after uniform normalization of a low spectral combination. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


structure Candidate (S : System c T M V) (D e : ℝ) (f u : Field) : Prop where
  smooth : Smooth T f
  source : CylQuasi.Source S f u
  sup : ∀ p, |f p| ≤ 2
  mass : sqMass (slab T) f ≤ D^2*T
  error : sqMass (slab T) u ≤ (D*e)^2*T
  force : ∀ p, |u p| ≤ D*e*√T
  graph : ∃ X : H T, (S.frame.B X:Field) = f ∧ ‖X‖ ≤ D*√T

lemma residual (hx : Smooth T (S.frame.B X))
    (he : S.op X = S.W (S.embed Y + S.offset • S.embed X)) :
    CylQuasi.Source S (S.frame.B X) (M*(S.frame.B Y : Field)) := by
  have hm : ⇑(S.op X) =ᵐ[volume.restrict (region (some T))]
      M*(S.frame.B Y : Field) + S.offset • (M*(S.frame.B X : Field)) := by
    rw [he,map_add,map_smul,System.embed,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,S.WW,S.WW]
    exact (Lp.coeFn_add ..).trans ((S.den_ae (S.frame.R_ae Y)).add
      ((Lp.coeFn_smul ..).trans ((S.den_ae (S.frame.R_ae X)).const_smul _)))
  have ha : Smooth T (S.L (S.frame.B X)) := by
    rw [← S.expression (hx.reg.of_le (by simp))]
    exact CylPatch.smooth_expression S.coeff S.frame.lines hx
  refine ⟨hx.reg.of_le (by simp),hx.per,S.frame.B_l2 X,S.den_l2 (S.frame.B_l2 Y),?_⟩
  have hv : Allowed (some T) (M*(S.frame.B Y : Field)) :=
    ⟨S.frame.pos,S.smooth.per.mul (S.frame.period Y)⟩
  have hu : Allowed (some T) (M*(S.frame.B X : Field)) :=
    ⟨S.frame.pos,S.smooth.per.mul (S.frame.period X)⟩
  have hb := hv.add (hu.smul S.offset)
  have hq : Allowed (some T) (S.L (S.frame.B X)) := ⟨S.frame.pos,ha.per⟩
  apply sub_eq_zero.mp
  exact (hq.sub hb).eq_zero (ha.reg.continuous.sub
    ((S.smooth.reg.continuous.mul (S.frame.B Y).continuous).add
      ((S.smooth.reg.continuous.mul hx.reg.continuous).const_smul S.offset)))
    (((S.image hx).symm.trans hm).mono fun p hp => sub_eq_zero.mpr hp)

lemma force_norm (ctl : Control S a L C) (Y : H T) :
    massNorm (some T) (M*(S.frame.B Y:Field)) ≤ 2*‖S.embed Y‖ := by
  have hp : ⇑(S.W (S.embed Y)) =ᵐ[volume.restrict (region (some T))]
      M*(S.frame.B Y:Field) := by
    rw [System.embed,ContinuousLinearMap.comp_apply,S.WW]
    exact S.den_ae (S.frame.R_ae Y)
  rw [massNorm_of_ae hp]
  exact ctl.W_bound _

def sizeConst (a L C : ℝ) := (2+6*(C*(2*(1+L))))*√(2*factor a L*volumeFactor)

lemma sizeConst_pos (ha : 0 < a) (hl : 0 < L) (hc : 0 < C) : 0 < sizeConst a L C := by
  have h1 := factor_pos ha hl
  have h2 := CylSize.factor_pos
  unfold sizeConst
  positivity

end Tangential.CylLow
