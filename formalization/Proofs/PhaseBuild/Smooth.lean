module
public import Proofs.PhaseBuild.Expansion

/-! The metric stays uniformly positive on an open neighbourhood of the deformation interval. -/
@[expose] public noncomputable section
namespace Tangential.PhaseBuild
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseUpper PhasePath PhaseSum PhaseSeries

variable {g : Geometry} {c : Cells} {A F : ℝ → Field} {P : Line}
  {I₀ ρ y s t I a : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}

namespace Built
variable (d : Built g c A I₀)

lemma smoothK (ht : 0 < t) (hq : q ∈ kRange I₀) :
    ContDiffAt ℝ ∞ (fun z : ℝ × KPoint => d.K z.1 z.2) (t,q) :=
  d.speed.radii.smooth (fun i => d.speed.reg i q hq) 0 ht

lemma smoothW (ht : 0 < t) (hx : x ∈ wRange I₀) :
    ContDiffAt ℝ ∞ (fun z : ℝ × WPoint => d.W z.1 z.2) (t,x) :=
  d.profile.radii.smooth (fun i => d.profile.reg i x hx) 0 ht

lemma periodK (t ρ y I : ℝ) : d.K t (ρ,y+g.ell,I) = d.K t (ρ,y,I) := by
  have hp : ∀ i, Function.Periodic (d.coeff.K i) (kShift g) := fun i => (d.coeff.rep i).periodic
  have hh := Radii.periodic (ζ:=d.ζ) (ε:=d.ε) (d:=fun q => q + kShift g)
    (F:=d.coeff.K) hp t (ρ,y,I)
  simpa only [K,kShift,Prod.mk_add_mk,add_zero] using hh

lemma periodW (t ρ y s : ℝ) (Z : Pt) :
    d.W t (ρ,y+g.ell,s,Z) = d.W t (ρ,y,s,Z) := by
  have hp : ∀ i, Function.Periodic (d.coeff.W i) (yShift g) :=
    fun i => (d.coeff.regular d.act d.geo i).period
  have hh := Radii.periodic (ζ:=d.ζ) (ε:=d.ε) (d:=fun q => q + yShift g)
    (F:=d.coeff.W) hp t (ρ,y,s,Z)
  simpa only [W,yShift,Prod.mk_add_mk,add_zero] using hh

def Valid (t : ℝ) := 0 < t ∧ t ≤ 1 ∧ 2*√t < g.r₀ ∧
  ∀ x : WPoint, |x.1| ≤ 2 → 1/2 ≤ d.approx.metric g t x

lemma valid : ∀ᶠ t in 𝓝[>] (0:ℝ), d.Valid t := by
  obtain ⟨C,hC,hb⟩ := (SectionCut.curvature_reg d.geo).bounds 0
  simp only [iteratedDeriv_zero] at hb
  obtain ⟨D,hD,hd⟩ := pulse_bound d.outer 1 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pulse,pow_one] at hd
  have hl : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha := (hl.const_mul (2*C)).mul_const D
  rw [mul_zero,zero_mul] at ha
  filter_upwards [SectionCut.valid d.geo,ha.eventually (ge_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num))] with t ht he
  refine ⟨ht.pos,ht.le,ht.radius,fun x hx => ?_⟩
  have hh : |x.1 * g.curvature x.2.1 * t * x.2.2.1 * d.ξ (√t * x.2.2.1)| ≤ 1/2 := by
    rw [show x.1 * g.curvature x.2.1 * t * x.2.2.1 * d.ξ (√t * x.2.2.1) =
      x.1 * g.curvature x.2.1 * √t * (d.ξ (√t * x.2.2.1) * (√t * x.2.2.1)) by
        linear_combination -x.1 * g.curvature x.2.1 * x.2.2.1 *
          d.ξ (√t * x.2.2.1) * (Real.sq_sqrt ht.pos.le)]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg t)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hx (hb _) (abs_nonneg _)
      (by norm_num)) (sqrt_nonneg _)) (hd _) (abs_nonneg _) (by positivity)).trans he
  change (1:ℝ)/2 ≤ 1 + x.1*g.curvature x.2.1*t*x.2.2.1*d.ξ (√t*x.2.2.1)
  linarith [(abs_le.mp hh).1]

theorem smoothFamily : d.approx.SmoothFamily I₀ g := by
  refine ⟨d.outer,d.inner,Wall.small_iff.mpr ?_⟩
  filter_upwards [d.valid] with t ht
  refine ⟨ht.2.2.1,fun q hq => ⟨d.smoothK ht.1 hq,d.periodK _ _ _ _⟩,
    fun x hx => ⟨d.smoothW ht.1 hx,d.periodW _ _ _ _ _,?_⟩⟩
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ht.2.2.2 x (by
    rw [abs_of_nonneg hx.1.1]
    exact hx.1.2.trans (by norm_num)))

end Built

end Tangential.PhaseBuild
