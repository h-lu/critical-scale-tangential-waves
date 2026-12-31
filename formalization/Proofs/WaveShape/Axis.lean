module
public import Proofs.WaveShape.Positive

/-! Orientation at zero action from the nonzero radial mode and the one-sided nonlinear family. -/
@[expose] public noncomputable section
namespace Tangential.WaveShape
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath CylColumns

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {α β μ ε C B K L : ℝ} {φ ψ : Profile} {p : WPoint}
  {q : ℝ × ℝ × ℝ} {f : Line} {u : Field}

lemma angle_axis (hf : ContDiffAt ℝ ∞ φ (1,y,0,0)) (Z : Pt) :
    fderiv ℝ (angular φ) (1,y,0,0) (0,0,0,Z) =
      fderiv ℝ φ (1,y,0,0) (0,0,0,rot Z) := by
  let q : ℝ → WPoint := fun r => (1,y,0,r • Z)
  have hz : q 0 = (1,y,0,0) := by simp [q]
  have hq : HasDerivAt q (0,0,0,Z) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk
        (by simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const Z)))
  rw [← hz] at hf ⊢
  have hu := ((angle_smooth hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hq
  have hv := (((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
     0 hq).clm_apply (hasDerivAt_const _ ((0,0,0,rot Z) : WPoint))
  have hw := (hasDerivAt_id' (0:ℝ)).mul hv
  simp only [one_mul,zero_mul,add_zero,Function.comp_apply] at hw
  apply hu.unique
  refine hw.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  have he : ((0,0,0,rot (r • Z)) : WPoint) = r • ((0,0,0,rot Z) : WPoint) := by
    ext <;> simp [rot]
  simp only [Function.comp_apply,Pi.mul_apply,angular,q,he,map_smul,smul_eq_mul]

lemma zero_slope (d : Built g c A I₀) (y α : ℝ) :
    slope d y 0 α = -sin α * PhaseProjection.column d y 0 := by
  simp only [slope,first,face,polar,mul_zero,sqrt_zero,zero_smul,dir,arm_t,PhaseSection.insert]
  exact CylNear.axis_diff d (ρ:=1) (y:=y) (t:=y) ⟨zero_le_one,le_rfl⟩ rfl 0 (-sin α,cos α)

lemma zero_bend (d : Built g c A I₀) (y α : ℝ) :
    bend d y 0 α = -cos α * PhaseProjection.column d y 0 := by
  have hp : ((1,y,0,0) : WPoint) ∈ wRange I₀ :=
    ⟨⟨zero_le_one,le_rfl⟩,PhaseDisk.act_zero.trans_le d.range.1.le⟩
  simp only [bend,first,face,polar,mul_zero,sqrt_zero,zero_smul,dir,arm_t,PhaseSection.insert,
    angle_axis (regular d hp)]
  exact CylNear.axis_diff d (ρ:=1) (y:=y) (t:=y) ⟨zero_le_one,le_rfl⟩ rfl 0 (rot (-sin α,cos α))

lemma slope_cont (d : Built g c A I₀) (hq : q.2.1 ∈ Icc 0 I₀) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => slope d z.1 z.2.1 z.2.2) q :=
  continuous_first (regular d (inside hq _ _))

lemma bend_cont (d : Built g c A I₀) (hq : q.2.1 ∈ Icc 0 I₀) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => bend d z.1 z.2.1 z.2.2) q :=
  continuous_first (angle_smooth (regular d (inside hq _ _)))

lemma orientation (d : Built g c A I₀) (y : ℝ) : 0 < PhaseProjection.column d y 0 := by
  obtain ⟨m,hm,hv⟩ := PhaseProjection.multiple d y
  have hu : PhaseProjection.column d y 0 ≠ 0 := by
    rw [hv,Geometry.φpath,d.geo.path_one]
    exact mul_ne_zero hm (mul_ne_zero (Real.rpow_pos_of_pos (d.geo.pos _) _).ne'
      (d.act.lines.lower_mode.2.2 _).ne')
  have ht : ContinuousAt (fun r => slope d y r (π/2)) 0 :=
    (slope_cont d (q:=(y,0,π/2)) ⟨le_rfl,d.range.1.le⟩).comp (f:=fun r => (y,r,π/2))
      (by fun_prop)
  have he : slope d y 0 (π/2) ≤ 0 := by
    apply le_of_tendsto (ht.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
    filter_upwards [Ioc_mem_nhdsGT d.range.1] with r hr
    exact (falls d hr y ⟨half_pos pi_pos,half_lt_self pi_pos⟩).le
  rw [zero_slope,sin_pi_div_two,neg_one_mul,neg_nonpos] at he
  exact he.lt_of_ne hu.symm

end Tangential.WaveShape
