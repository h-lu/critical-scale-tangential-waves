module
public import Proofs.CylReturn.Uniform

/-! Uniform norm bounds for the inverse on the actual graph, independently of the period. -/
@[expose] public noncomputable section
namespace Tangential.CylLow
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild Galerkin CylForm CylStrip CylPath CylColumns CylSize CylReturn

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

open scoped RealInnerProductSpace
variable {M V f u : Field} {B C D T L l e : ℝ} {S : System c T M V} {X Y : H T}


structure Control (S : System c T M V) (a L C : ℝ) : Prop where
  conf : ∀ p : Pt, 1+a*|p.1| ≤ S.Z p
  shift : S.offset = L
  met : ∀ p, M p ∈ Icc (1/2:ℝ) 2
  small : SmallMetric M 1
  long : 1 ≤ T
  coercive : ∀ X, ‖X‖ ≤ C*‖S.op X‖

lemma norm_m (ha : 0 < a) (hb : 0 < b) (h : CylForm.Confines c M V a b S.offset) :
    ‖S.coeff.m‖ ≤ b+2 := by
  refine (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ b+2)).mpr fun p => ?_
  have hc := S.frame.lines.isUpper.pos p.1
  have he := S.potential p
  obtain ⟨h1,h2⟩ := h p
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hc <;>
    linarith only [he,h1,h2,hc,mul_pos ha hc,mul_pos hb hc]

lemma change_bound (S : System c T M V) (hm : SmallMetric M r) :
    ‖CylBase.change S.frame S.coeff.d S.coeff.e S.coeff.j S.coeff.k‖ ≤ 16*r := by
  have hr := (abs_nonneg _).trans (hm.2.1 0)
  apply CylBase.change_bound <;> apply (BoundedContinuousFunction.norm_le hr).mpr <;>
    intro x <;> rw [Real.norm_eq_abs]
  · simpa [← S.normal x,add_comm] using hm.2.1 x
  · simpa [← S.tangent x,add_comm] using hm.2.2.1 x
  · rw [congrFun S.first]
    exact hm.2.2.2.1 x
  · rw [congrFun S.second]
    exact hm.2.2.2.2 x

lemma inv_estimate (ha : 0 < a) (hb : 0 < b) (h : CylForm.Confines c M V a b S.offset)
    (hm : SmallMetric M r) (hr : (1+(b+2)*a⁻¹)*(16*r) ≤ 1/2) (X : H T) :
    ‖X‖ ≤ 2*(1+(b+2)*a⁻¹)*‖S.op X‖ := by
  let Q := CylBase.change S.frame S.coeff.d S.coeff.e S.coeff.j S.coeff.k
  have hl : CylBase.lower c a S.coeff.m := fun p => (h p).1.trans_eq (S.potential p).symm
  have hd := CylBase.bound S.frame ha hl (norm_m ha hb h) X
  have he : CylBase.diagonal S.frame S.coeff.m X = S.op X + Q X := by
    change _ = CylBase.diagonal S.frame S.coeff.m X - Q X + Q X
    rw [sub_add_cancel]
  have hi : ‖Q X‖ ≤ 16*r*‖X‖ := Q.le_of_opNorm_le (change_bound S hm) _
  rw [he] at hd
  have hh := hd.trans (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add le_rfl hi))
    (by positivity))
  linarith only [hh,mul_le_mul_of_nonneg_right hr (norm_nonneg X)]

end Tangential.CylLow
