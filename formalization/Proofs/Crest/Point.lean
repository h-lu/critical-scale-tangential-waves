module
public import Proofs.Crest.Bound

/-! The pointwise variables in the two sign tests. Here w denotes the second derivative of the potential. -/
@[expose] public noncomputable section
namespace Tangential.Crest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

structure Point where
  x : ℝ
  v : ℝ
  u : ℝ
  w : ℝ
  f : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  l : ℝ
  G : ℝ

def point (c : Cells) (f k : Line) (s : ℝ) : Point :=
  ⟨s^2,c.V s,c.slopeV s,deriv (deriv c.V) s,f s,rate f s,rate k s,k s/f s,rate (Gamma f) s,Gamma f 0⟩

namespace Point
variable (p : Point)

def P := 3/4-p.x*p.a-1/(4*p.f)
def J := 2*p.v + p.x*p.u - 5*p.f/4 - 1/2 + p.v/(4*p.f)
def R := p.v-p.f+p.c-7*p.a/4+p.b*p.P
def base := 3*p.u+p.w+5*p.a*p.f/4 + (p.u+p.v*p.a)/(4*p.f)
def D := p.base+p.J*(p.b-p.a)-2*p.b*p.c

structure Valid : Prop where
  xpos : 0 ≤ p.x
  vpos : 1 ≤ p.v
  upos : 0 < p.u
  fpos : 0 < p.f
  apos : 0 < p.a
  cpos : 0 < p.c
  ca : p.c ≤ p.a
  ab : p.a ≤ p.b
  al : p.a ≤ p.l
  bc : p.b*p.c ≤ p.a*p.l
  ode : p.f = p.v+p.a+p.c-p.x*p.a*p.l
  energy : p.v-2*p.f/3 < p.x*p.a^2
  quadratic : p.f ≤ p.v+2*p.a-p.x*p.a^2

lemma Valid.negative {p : Point} (h : p.Valid) (hp : p.P ≤ 0) : p.R < 0 := by
  have he := mul_le_mul_of_nonpos_right h.ab hp
  have ht : 0 < p.a/(4*p.f) := div_pos h.apos (mul_pos (by norm_num) h.fpos)
  unfold R P at *
  rw [show p.a*(3/4-p.x*p.a-1/(4*p.f)) = 3*p.a/4 - p.x*p.a^2 - p.a/(4*p.f) by ring] at he
  linarith only [h.energy,h.fpos,h.ca,he,ht]

end Point

namespace Law
variable {c : Cells} {f k : Line} (h : Law c f k)
include h

lemma valid {s : ℝ} (hs : 0 ≤ s) : (point c f k s).Valid :=
  ⟨sq_nonneg s,h.lines.V_min s,h.lines.slopeV_pos s,h.fp s,h.fp_rate s,
    div_pos (h.kp s) (h.fp s),h.ratio_le s,h.k_ge hs,h.rate_le s,h.product_le s,
    h.identity s,h.lower hs,h.quadratic s⟩

lemma f_D (s : ℝ) : HasDerivAt f (-s*rate f s*f s) s := by
  rw [mul_assoc,rate_mul (h.fp s),neg_mul]
  exact h.fc.derivative s

lemma k_D (s : ℝ) : HasDerivAt k (-s*rate k s*k s) s := by
  rw [mul_assoc,rate_mul (h.kp s),neg_mul]
  exact h.kc.derivative s

lemma third (s : ℝ) : HasDerivAt (deriv (deriv f))
    (s*c.slopeV s*f s+(c.V s-2*f s)*deriv f s+deriv k s) s := by
  have hf := (h.fc.diff s).hasDerivAt
  rw [h.equation]
  exact ((((slope h.lines s).mul hf).sub (hf.mul hf)).add
    (h.kc.diff s).hasDerivAt).congr_deriv (by ring)

lemma dil_deriv (s : ℝ) : HasDerivAt (dilation f)
    (7/4*deriv f s + s*deriv (deriv f) s) s := by
  have hf := (h.fc.diff s).hasDerivAt
  exact ((((hf.const_mul 3).div_const 4).fun_add
    ((hasDerivAt_id' s).fun_mul (deriv2 h.fc s))).sub_const (1/4)).congr_deriv (by ring)

lemma dil_second (s : ℝ) : deriv (deriv (dilation f)) s =
    11/4*deriv (deriv f) s + s*(s*c.slopeV s*f s+(c.V s-2*f s)*deriv f s+deriv k s) := by
  rw [show deriv (dilation f) = fun t => 7/4*deriv f t + t*deriv (deriv f) t from
      funext fun t => (h.dil_deriv t).deriv,
    (((deriv2 h.fc s).const_mul (7/4)).fun_add ((hasDerivAt_id' s).fun_mul (h.third s))).deriv]
  ring

end Law
end Tangential.Crest
