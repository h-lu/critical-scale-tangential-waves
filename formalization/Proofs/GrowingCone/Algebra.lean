module
public import Proofs.GrowingCone.Span

/-! The two cone inequalities along a translating section determine its orientation. -/
@[expose] public noncomputable section
namespace Tangential.GrowingCone
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation Data

def ratio (H G : ℝ) : ℝ := (G + κCone*H)/(2*κCone)

lemma direction {L J H G B : ℝ} (hB : B ≠ 0) (hJ : J ≠ 0)
    (hp : ∀ b : ℝ, L-b*J ≤ 2*κCone*ratio H (G-b*B)^2)
    (hm : ∀ b : ℝ, -(L-b*J) ≤ 2*κCone*ratio H (-(G-b*B))^2) :
    0 < J * (B*H) := by
  let m := J/B
  have he : m*B = J := div_mul_cancel₀ _ hB
  have hn : m ≠ 0 := div_ne_zero hJ hB
  let x := (G + κCone*H - κCone*m)/B
  let y := (G - κCone*H + κCone*m)/B
  have hx : x*B = G+κCone*H-κCone*m := div_mul_cancel₀ _ hB
  have hy : y*B = G-κCone*H+κCone*m := div_mul_cancel₀ _ hB
  have h1 := hp x
  have h2 := hm y
  rw [hx,← he,show x*(m*B) = m*(x*B) by ring,hx] at h1
  rw [hy,← he,show y*(m*B) = m*(y*B) by ring,hy] at h2
  unfold ratio κCone at h1 h2
  ring_nf at h1 h2
  have h : 0 < m*H := by linarith only [h1,h2,sq_pos_of_ne_zero hn]
  rw [← he,show m*B*(B*H) = m*H*B^2 by ring]
  exact mul_pos h (sq_pos_of_ne_zero hB)

def flux (D : Field) (z : ℝ) := dot (row (dy D) z) (row D z)

variable {c : Cells} {w D : Field} {ν : ℝ}

lemma plus (h : Solution c w ν D) (z : ℝ) :
    flux D z ≤ 2*κCone*ratio (observe D z) (observe (dy D) z)^2 :=
  sub_nonpos.mp (h.sign z)

lemma minus (h : Solution c w ν D) (z : ℝ) :
    -flux D z ≤ 2*κCone*ratio (observe D z) (-observe (dy D) z)^2 := by
  have hh := plus h.reverse (-z)
  simpa only [flux,observe,dot,row,rev_dy h.field.1,rev,neg_neg,neg_mul,integral_neg] using hh

end Tangential.GrowingCone

