module
public import Proofs.PhaseShift.Limits

/-! The inhomogeneous normal equation for the first upper coefficient. -/
@[expose] public noncomputable section
namespace Tangential.PhaseShift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseUpper Wall.Expansion TubeMeasure

variable {g : Geometry} {c : Cells} {F A T : ℝ → Field} {P : Line}
  {I t y s δ a C : ℝ} {u v : Field} {f : Line} {x : Pt}

lemma square_limit (h : Trace g c A T δ) (x : Pt) :
    Tendsto (fun t => ((T t x)^2 - (term T 0 x)^2)/t) (𝓝[>] (0:ℝ))
      (𝓝 (2 * term T 0 x * term T 1 x)) := by
  have he : Tendsto (fun t => (T t x - term T 0 x)/t) (𝓝[>] (0:ℝ)) (𝓝 (term T 1 x)) := by
    refine ((h.series.rest h.radius 1).first h.radius x).congr fun t => ?_
    exact rem_value _ _
  have hh : Tendsto (fun t => T t x) (𝓝[>] (0:ℝ)) (𝓝 (term T 0 x)) := h.series.first h.radius x
  have hz := (hh.add_const (term T 0 x)).mul he
  rw [← two_mul] at hz
  exact hz.congr fun t => by rw [sq_sub_sq,mul_div_assoc]

lemma balance {f r : Line} {b L J : ℝ}
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = t*r t)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 J))
    (hf : Tendsto (fun t => (f t - b)/t) (𝓝[>] 0) (𝓝 L)) : L = J := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb : b = 0 := by
    have hh := (ht.mul hr).sub (ht.mul hf)
    rw [zero_mul,zero_mul,sub_zero] at hh
    refine tendsto_nhds_unique tendsto_const_nhds (hh.congr' ?_)
    filter_upwards [he,self_mem_nhdsWithin] with t h (hp : 0 < t)
    rw [mul_div_cancel₀ _ hp.ne',h]
    ring
  apply tendsto_nhds_unique hf
  refine hr.congr' ?_
  filter_upwards [he,self_mem_nhdsWithin] with t h (hp : 0 < t)
  rw [hb,sub_zero,h,mul_div_cancel_left₀ _ hp.ne']

theorem upper (hg : g.Admissible) (hu : g.Upper c A) (h : Trace g c A T δ) (y s : ℝ) :
    -dy (dy (term T 1)) (y,s) + 2 * g.B₀ c.upper y s * term T 1 (y,s) =
      g.curvature y * deriv (g.B₀ c.upper y) s + crossing g (y,s) + lap g.p (g.γ y) := by
  let x := (y,s)
  have hh := ((second_limit h x).neg.add (square_limit h x)).sub (source hg x)
  have he := balance (b:=-dy (dy (term T 0)) x + term T 0 x ^ 2 - (g.κ x.1*x.2)^2)
    (equation hg hu h x) (right_limit hg h x) (hh.congr fun t => by
      unfold left
      ring)
  rw [h.start] at he
  change -dy (dy (term T 1)) (y,s) + 2*g.B₀ c.upper y s*term T 1 (y,s) -
    crossing g (y,s) = g.curvature y*deriv (g.B₀ c.upper y) s + lap g.p (g.γ y) at he
  linarith only [he]

end Tangential.PhaseShift
