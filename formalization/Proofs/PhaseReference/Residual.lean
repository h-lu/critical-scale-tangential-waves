module
public import Proofs.PhaseReference.Center

/-! Uniform physical error of the reference state, including the cutoff annulus and the exterior. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

variable (d : Built g c A I)

lemma inside (ht : d.Valid t) (hs : Regular d t) (hx : x ∈ cover g t)
    (hi : |√t*x.2| < 1) :
    g.residual A t (d.approx.ref t) (chart g t x) = error d t (point x) := by
  rw [physical d.geo (sheet_smooth d ht.1) (reference_test d ht).1 hx
    (fun _ hp => read d ht.1 hp)]
  simp only [error,defect,equation,reaction,Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,metric d hi,state d hi,normal_eq d hi,tangent_eq d hs hi]
  rfl

lemma outer_zero (ht : d.Valid t) (hx : x ∈ cover g t) (hi : 1 ≤ |√t*x.2|) :
    g.residual A t (d.approx.ref t) (chart g t x) = 0 := by
  have he : d.sheet t =ᶠ[𝓝 x] (0 : Field) := by
    have hh : (1:ℝ)/2 < |√t*x.2| := lt_of_lt_of_le (by norm_num) hi
    filter_upwards [(show ContinuousAt (fun y : Pt => |√t*y.2|) x by fun_prop).eventually
      (lt_mem_nhds hh)] with y hy
    rw [Built.sheet,PhaseSeries.vanishes d.inner (le_of_lt hy),zero_mul,Pi.zero_apply]
  have ht₀ : transport g t (d.sheet t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [TubeLap.dx_congr he] with y hy
    rw [transport,hy]; simp [dx]
  have hn : factor g t * dy (d.sheet t) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [TubeLap.dy_congr he] with y hy
    rw [Pi.mul_apply,hy]; simp [dy]
  rw [physical d.geo (sheet_smooth d ht.1) (reference_test d ht).1 hx
    (fun _ hp => read d ht.1 hp),he.eq_of_nhds,(TubeLap.dx_congr ht₀).eq_of_nhds,
    (TubeLap.dy_congr hn).eq_of_nhds]
  simp [dx,dy]

theorem residual : Flat fun e h => Uniform g.Ω (g.residual A h (d.approx.ref h)) e := by
  apply real_orders (fun {_ _ _} hab hh x hx => (hh x hx).trans hab)
  intro n
  obtain ⟨C,hC,hb⟩ := (flat_error d n).base 0
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [hb,d.valid,regular d] with t h ht hs x _
  have hp := ht.1
  by_cases hx : x ∈ TubeMeasure.zone g
  · obtain ⟨p,hm,rfl⟩ := ReflectLift.coordinates ⟨d.geo,hp⟩ hx
    by_cases hi : |√t*p.2| < 1
    · rw [inside d ht hs hm hi]
      simpa only [weight,zero_mul,exp_zero,one_mul] using h _ (center d p)
    rw [outer_zero d ht hm (not_lt.mp hi),abs_zero]
    positivity
  rw [zero_residual (zero_near (off_tube d ht hx)),abs_zero]
  positivity

end Tangential.PhaseReference
