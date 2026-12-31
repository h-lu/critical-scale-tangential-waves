module
public import Proofs.LevelPower.Chain

/-! The forward recurrence holds pointwise in the original physical coordinates. -/
@[expose] public noncomputable section
namespace Tangential.LevelPower
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection ReflectLevel Wall Deformation LevelSplit LevelPure LevelInverse
open scoped RealInnerProductSpace

variable {g : Geometry} {h k a d : ℝ} {u R f : Field} {x y : graph g.Ω}
  {n m N : ℕ} {S : Wall.System g h u}

variable {w : Field}

lemma strong (S : Wall.System g h u) (hx : Rep x (jet f)) (hy : Rep y (jet w))
    (hf : ContDiffOn ℝ ∞ f g.closed) (hw : ContDiffOn ℝ ∞ w g.closed)
    (he : ∀ z, shifted S k x z = d * ⟪J g.Ω y,J g.Ω z⟫) :
    ∀ p ∈ g.Ω, TubeLap.op h (TubeWeak.pot g h u (-k)) f p = d * w p := by
  let L : H g.Ω := (h^2)⁻¹ • (d • J g.Ω y - k • J g.Ω x - Wall.mult S.w (J g.Ω x))
  let G : Field := fun p => (h^2)⁻¹ * (d*w p-k*f p-g.potential h u p*f p)
  have hl : Poisson x L := by
    intro z
    have hh := he z
    rw [LevelInverse.apply,S.components] at hh
    unfold L
    rw [real_inner_smul_left,inner_sub_left,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,← div_eq_inv_mul,eq_div_iff (pow_ne_zero _ S.positive.ne')]
    linarith only [hh]
  have hv : ⇑L =ᵐ[μ g.Ω] G := by
    have h₁ := (Lp.coeFn_smul d _).trans (hy.val.const_smul d)
    have h₂ := (Lp.coeFn_smul k _).trans (hx.val.const_smul k)
    have h₃ := (Lp.coeFn_sub ..).trans (h₁.sub h₂)
    have h₄ := (Lp.coeFn_sub ..).trans (h₃.sub (S.coeff hx.val))
    exact (Lp.coeFn_smul ..).trans (h₄.const_smul _)
  have hg : ContinuousOn G g.closed := continuousOn_const.mul
    (((continuousOn_const.mul hw.continuousOn).sub (continuousOn_const.mul hf.continuousOn)).sub
      (S.smooth.continuousOn.mul hf.continuousOn))
  intro p hp
  have hh := Wall.interior S.dom.opened hx.form.1 ((poisson_iff hx hv).mp hl)
    (hf.mono subset_closure) EventuallyEq.rfl (hg.mono subset_closure) EventuallyEq.rfl p hp
  unfold G at hh
  rw [← div_eq_inv_mul,eq_div_iff (pow_ne_zero _ S.positive.ne')] at hh
  rw [TubeLap.op,TubeWeak.pot]
  linarith only [hh]

end Tangential.LevelPower
