module
public import Proofs.Crest.Rates

/-! Elimination of the central moments. After fixing the two nonnegative slacks, a positive divided difference reduces the cube to one face. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Central

def floorJ (v F D r t S : ℝ) :=
  (D*r + 2*F + v^2 + 9/2*(r-S) - 81/16*(1-t))/6

def upper (v F D r t S : ℝ) :=
  let J := floorJ v F D r t S
  ((D+15)*J + 6*F*r + 3*(v^2/2)*r + v^4/20 - 3*(D*r+2*F+v^2) + 9/4*S)/7 -
    2*(10/3)*J + ((10/3)^2+2*(13/6))*r - 2*(10/3)*(13/6) + (13/6)^2

def face (q y : ℝ) := (300000*q*y^2 + 670000*q*y + 787500*q +
  300000*y^3 + 407875*y^2 + 851775*y + 15252)/9450000

def quotient (v q y : ℝ) :=
  (120000*q*y + 177000*v^3 + 60000*v^2*(1-y) + 418700*v^2 + 60000*v*y^2 +
    (3424720-61000*y-300000*q)*v + 276000*y^2 + 197775*y + (6089832-550000*q))/3780000

set_option maxHeartbeats 600000 in
lemma decomposition (v t S : ℝ) :
    upper v (v+1+t) (2*(v+1+t)-v) ((2*(v+1+t)-v+v^2/2-S)/3) t S =
      -face (S-t) (1-t) - (3/5-v)*quotient v (S-t) (1-t) := by
  unfold upper floorJ face quotient
  ring

lemma impossible {v t S F D r : ℝ} (hv : 0 < v) (hs : v ≤ 3/5)
    (ht : 0 < t) (hu : t ≤ 1) (hl : t ≤ S) (hr : 1 ≤ r)
    (hF : F = v+1+t) (hD : D = 2*F-v) (he : 3*r = D + v^2/2 - S) :
    upper v F D r t S < 0 := by
  have hb : S-t ≤ 1 := by
    linarith only [hF,hD,he,hr,hu,hs,pow_le_pow_left₀ hv.le hs 2]
  have hp : 0 < face (S-t) (1-t) := by
    have := sub_nonneg.mpr hl
    have := sub_nonneg.mpr hu
    unfold face
    positivity
  have hq : 0 ≤ quotient v (S-t) (1-t) := by
    have h₁ : 0 ≤ (3424720-61000*(1-t)-300000*(S-t)) := by linarith only [ht,hb]
    have h₂ : 0 ≤ (6089832-550000*(S-t)) := by linarith only [hb]
    have h₃ := sub_nonneg.mpr hl
    have h₄ := sub_nonneg.mpr hu
    have h₅ : 0 ≤ 1-(1-t) := by linarith only [ht]
    unfold quotient
    positivity
  rw [show r = (D + v^2/2-S)/3 by linarith only [he],hD,hF,decomposition]
  exact sub_neg.mpr ((neg_lt_zero.mpr hp).trans_le (mul_nonneg (sub_nonneg.mpr hs) hq))

end Central
end Tangential.Crest
