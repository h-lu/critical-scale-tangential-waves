module
public import Proofs.Crest.Cube

/-! The moment recurrences and three nonnegative square tests force the reciprocal rate above three fifths. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

namespace Central

structure Tests (v t S C T r J R F D G E : ℝ) : Prop where
  vp : 0 < v
  tp : 0 < t
  tu : t ≤ 1
  sl : t ≤ S
  rl : 1 ≤ r
  F_eq : F = v+1+t
  D_eq : D = 2*F-v
  Gp : 0 ≤ G
  Eu : E ≤ v^4/20
  first : 3*r = D+v^2/2-S
  second : 5*J = D*r+2*F+v^2+G-C
  third : 7*R = D*J+6*F*r+3*(v^2/2)*r+3*G+E-T
  square_k : 0 ≤ T-3*C+9/4*S
  square_g : 0 ≤ J-C-9/2*(r-S)+81/16*(1-t)
  square_f : 0 ≤ R-2*(10/3)*J+((10/3)^2+2*(13/6))*r-2*(10/3)*(13/6)+(13/6)^2

theorem reciprocal {v t S C T r J R F D G E : ℝ} (h : Tests v t S C T r J R F D G E) :
    3/5 < v := by
  by_contra! hv
  have hu := impossible h.vp hv h.tp h.tu h.sl h.rl h.F_eq h.D_eq h.first
  have hl : floorJ v F D r t S ≤ J := by
    unfold floorJ
    linarith only [h.square_g,h.Gp,h.second]
  have hs : 0 ≤ 2*(10/3) - (D+15)/7 := by linarith only [h.F_eq,h.D_eq,h.tu,hv]
  have hd := mul_nonneg hs (sub_nonneg.mpr hl)
  unfold upper at hu
  dsimp only at hu
  linarith only [hu,hd,h.square_k,h.square_f,h.third,h.second,h.Eu]

end Central
end Tangential.Crest
