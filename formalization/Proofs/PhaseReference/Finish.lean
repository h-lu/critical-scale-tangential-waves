module
public import Proofs.PhaseReference.Residual

/-! First-order comparison with the reference deficit and the complete approximation. -/
@[expose] public noncomputable section
namespace Tangential.PhaseReference
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBuild PhaseBound PhaseWindow PhaseMetric TubeMeasure

variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I t y s r : ℝ} {x z : Pt} {u v : Field} {f : Profile} {n : ℕ}

variable (d : Built g c A I)

lemma leading (x : Pt) : d.coeff.W 0 (point x) =
    twoThirds (g.κ x.1) * c.w₀ (third (g.κ x.1)*x.2) := by
  have hh := d.coeff.leading d.act d.geo d.range.2 (ρ:=1) ⟨zero_le_one,le_rfl⟩ x.1 x.2 0
    (I:=0) ⟨le_rfl,d.range.1.le⟩
  simpa [point,polar,Geometry.Wpath,d.geo.path_one,Cells.F,liftLine] using hh

lemma difference :
    Rapid (PhaseWindow.window I) 1 (cut d - fun _ => d.coeff.W 0) := by
  have he := (truncate d 1).error.add (compareW d 0).error
  have hh : approxW d 0 = fun _ => d.coeff.W 0 := by
    funext t x
    simp [expandW]
  rw [hh,sub_add_sub_cancel] at he
  exact he

theorem reference : d.approx.Reference g c A := by
  refine ⟨Wall.small_iff.mpr ?_,residual d,?_⟩
  · filter_upwards [d.valid] with t ht
    exact ⟨(reference_test d ht).1.contDiffOn,neumann d.geo.1 (reference_test d ht),lift d ht⟩
  obtain ⟨C,hC,hb⟩ := (difference d).base 0
  refine ⟨C,hC,Wall.small_iff.mpr ?_⟩
  filter_upwards [hb,d.valid] with t ht h y r hr
  have he := ht _ (center d (y,r/t))
  simp only [weight,zero_mul,exp_zero,one_mul,pow_one,Pi.sub_apply,leading] at he
  rw [on_tube d h.1 hr,Geometry.S,mul_div_assoc]
  exact he

theorem realization : d.approx.Realization g c A I :=
  ⟨d.smoothFamily,d.expansions,PhaseAction.approximate d,reference d,d.frequency⟩

end Tangential.PhaseReference
