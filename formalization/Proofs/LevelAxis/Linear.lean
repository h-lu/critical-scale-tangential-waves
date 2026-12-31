module
public import Proofs.LevelAxis.Projection

/-! A continuous linear map on mass classes representing the normal moment. -/
@[expose] public noncomputable section
namespace Tangential.LevelAxis
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit
open scoped RealInnerProductSpace

variable {g : Geometry} {h a y : ℝ} {R f u : Field} {w : Double} {v : Jet}
  {x : graph g.Ω}

variable (b : Setup g h R)

abbrev Scalar (g : Geometry) := Lp ℝ 2 (Y g)

def axis (b : Setup g h R) (w : H g.Ω) : Scalar g :=
  (panel_bound b (Lp.memLp w)).1.toLp _

lemma axis_rep {w : H g.Ω} (hw : ⇑w =ᵐ[μ g.Ω] f) :
    ⇑(axis b w) =ᵐ[Y g] g.projected h R f :=
  ((panel_bound b (Lp.memLp w)).1.coeFn_toLp).trans
    (ae_restrict_of_ae (TubeSource.projected_ae b hw (TubeLap.base b)))

def linear (b : Setup g h R) : H g.Ω →ₗ[ℝ] Scalar g where
  toFun := axis b
  map_add' w t := by
    apply Lp.ext
    refine (axis_rep b (Lp.coeFn_add w t)).trans (EventuallyEq.trans ?_ (Lp.coeFn_add ..).symm)
    filter_upwards [axis_rep b (EventuallyEq.rfl (f:=⇑w)),axis_rep b (EventuallyEq.rfl (f:=⇑t)),
      b.toTube.fibers (Lp.memLp w),b.toTube.fibers (Lp.memLp t)] with y hw ht hy hy'
    exact (b.add_fiber hy hy').trans (congrArg₂ (· + ·) hw.symm ht.symm)
  map_smul' k w := by
    apply Lp.ext
    refine (axis_rep b (Lp.coeFn_smul k w)).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm)
    filter_upwards [axis_rep b (EventuallyEq.rfl (f:=⇑w))] with y hw
    exact (projected_smul g h R w k y).trans (congrArg (k * ·) hw.symm)

lemma axis_sq (w : H g.Ω) :
    ‖linear b w‖^2 = ∫ y, g.projected h R w y ^ 2 ∂Y g := by
  change ‖axis b w‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [axis_rep b (EventuallyEq.rfl (f:=⇑w))] with y hy
  simp only [Real.inner_apply,hy,pow_two]

lemma bounded : ∃ k : ℝ, ∀ w : H g.Ω, ‖linear b w‖ ≤ k * ‖w‖ := by
  obtain ⟨d,hd,hb⟩ := factor_lower b.geo
  have hc : 0 < h*d^2 := mul_pos b.pos (sq_pos_of_pos hd)
  refine ⟨(√(h*d^2))⁻¹,fun w => ?_⟩
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 hc)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hc.le,axis_sq b]
  exact (mass_bound b hd (hb h) (Lp.memLp w)).trans_eq
    (Wall.sq_eq (u:=w) EventuallyEq.rfl).symm

def trace (b : Setup g h R) : H g.Ω →L[ℝ] Scalar g :=
  (linear b).mkContinuous (bounded b).choose (bounded b).choose_spec

lemma trace_rep (hx : Rep x v) :
    ⇑(trace b (J g.Ω x)) =ᵐ[Y g] g.projected h R v.1 :=
  axis_rep b hx.val

end Tangential.LevelAxis
