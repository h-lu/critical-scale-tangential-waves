module
public import Proofs.PhaseLower.Unique

/-! The normal Taylor coefficient of the squared crossing profile. -/
@[expose] public noncomputable section
namespace Tangential.PhaseShift
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseUpper Wall.Expansion TubeMeasure

variable {g : Geometry} {c : Cells} {F A T : ℝ → Field} {P : Line}
  {I t y s δ a C : ℝ} {u v : Field} {f : Line} {x : Pt}

lemma taylor (f : Line) (t : ℝ) :
    taylorWithinEval f 2 univ 0 t = f 0 + t * deriv f 0 + t^2 / 2 * deriv (deriv f) 0 := by
  rw [taylor_within_apply]
  norm_num [Finset.sum_range_succ,iteratedDerivWithin_univ,iteratedDeriv_eq_iterate,
    Nat.factorial,Function.iterate_succ_apply,smul_eq_mul]
  left
  ring

lemma second (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) :
    Tendsto (fun t => (f t / t - deriv f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 (deriv (deriv f) 0 / 2)) := by
  have hh := ((taylor_isLittleO_univ (n:=2) (x₀:=0) (hf.of_le (by simp))).tendsto_div_nhds_zero
    ).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have he := hh.add_const (deriv (deriv f) 0/2)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [taylor,hz,zero_add,sub_zero]
  field_simp
  ring

lemma squared (hf : ContDiff ℝ ∞ f) (hz : f 0 = 0) :
    Tendsto (fun t => ((f t/t)^2 - deriv f 0 ^ 2)/t) (𝓝[>] (0:ℝ))
      (𝓝 (deriv f 0 * deriv (deriv f) 0)) := by
  have hl : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 (deriv f 0)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp
      ((hf.differentiable (by simp)) 0).hasDerivAt
    simpa [hz,div_eq_inv_mul,smul_eq_mul] using h.mono_left (nhdsGT_le_nhdsNE 0)
  have he := (second hf hz).mul (hl.add_const (deriv f 0))
  rw [show deriv (deriv f) 0 / 2 * (deriv f 0 + deriv f 0) =
    deriv f 0 * deriv (deriv f) 0 by ring] at he
  exact he.congr (fun t => by rw [sq_sub_sq,div_mul_eq_mul_div,mul_comm])

end Tangential.PhaseShift
