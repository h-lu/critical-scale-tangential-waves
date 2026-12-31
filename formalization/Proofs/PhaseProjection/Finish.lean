module
public import Proofs.PhaseProjection.Project
public import Proofs.PhaseLower.Unique

/-! Uniform second-order remainder in the integrated frequency at the physical endpoint. -/
@[expose] public noncomputable section
namespace Tangential.PhaseProjection
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhasePath PhaseOrbit PhaseLaw PhaseLinear PhaseLinear.Built PhaseBracket
open PhaseDecay hiding wave

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t s y : ℝ} {p q : Point} {u v : Data} {k : Point → ℝ}

variable (d : PhaseBuild.Built g c A I)

include d in
lemma in_range (y : ℝ) : (1,y,0) ∈ kRange I :=
  ⟨⟨zero_le_one,le_rfl⟩,left_mem_Icc.mpr d.range.1.le⟩

lemma leading (y : ℝ) : d.coeff.K 0 (1,y,0) = g.K₀ c y 0 := by
  rw [d.coeff.start]
  simp only [Geometry.Kpath,Geometry.K₀,Geometry.jy,d.geo.path_one]

lemma leading_integral :
    (∫ y in (0:ℝ)..g.ell, d.coeff.K 0 (1,y,0)) = g.D c := by
  simp_rw [leading d]
  exact Geometry.Admissible.D_zero d.act

lemma coefficient (i : ℕ) :
    IntervalIntegrable (fun y => d.coeff.K i (1,y,0)) volume 0 g.ell := by
  suffices Continuous (fun y => d.coeff.K i (1,y,0)) from this.intervalIntegrable _ _
  rw [continuous_iff_continuousAt]
  exact fun y => ((d.coeff.rep i).reg d.act d.geo d.range.2 (in_range d y)).continuousAt.comp
    (f:=fun y => (1,y,0)) (by fun_prop)

lemma actual (ht : 0 < t) :
    IntervalIntegrable (fun y => d.K t (1,y,0)) volume 0 g.ell := by
  suffices Continuous (fun y => d.K t (1,y,0)) from this.intervalIntegrable _ _
  rw [continuous_iff_continuousAt]
  exact fun y => (d.speed.smooth 0 ht (in_range d y)).continuousAt.comp
    (f:=fun y => (1,y,0)) (by fun_prop)

lemma error :
    Estimate fun C t => |d.approx.Dh g t 0 - g.D c +
      t * (∫ y in (0:ℝ)..g.ell, -d.coeff.K 1 (1,y,0))| ≤ C * t^2 := by
  obtain ⟨C,hC,h⟩ := d.speed_error 1 0
  refine ⟨C*g.ell,mul_pos hC d.geo.length,Wall.small_iff.mpr ?_⟩
  filter_upwards [Wall.small_iff.mp h,self_mem_nhdsWithin] with t hh ht
  change |(∫ y in (0:ℝ)..g.ell, d.K t (1,y,0)) - g.D c + _| ≤ _
  rw [← leading_integral d,intervalIntegral.integral_neg,mul_neg,← sub_eq_add_neg,
    sub_sub,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (coefficient d 0) ((coefficient d 1).const_mul t),
    ← intervalIntegral.integral_sub (actual d ht)
      ((coefficient d 0).add ((coefficient d 1).const_mul t)),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=C*t^2) ?_).trans ?_
  · intro y _
    simpa [norm_iteratedFDeriv_zero,Finset.sum_range_succ] using hh _ (in_range d y)
  · rw [sub_zero,abs_of_pos d.geo.length]
    exact le_of_eq (by ring)

theorem first_shift : g.FirstShift c d.approx := by
  refine ⟨PhaseLinear.correction d,lower_correction d,
    fun _ hf => PhaseLower.unique d.act d.geo hf (lower_correction d),?_⟩
  simp only [frequency d]
  exact error d

end Tangential.PhaseProjection
