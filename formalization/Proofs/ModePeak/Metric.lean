module
public import Proofs.ModePeak.Penalize

/-! Uniform bounds for the actual tube metric on the full open cover. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

structure Coefficients (g : Geometry) (h d L : ℝ) : Prop where
  lower : ∀ p ∈ cover g h, d ≤ factor g h p ^ 2
  upper : ∀ p ∈ cover g h, factor g h p ^ 2 ≤ 4
  first : ∀ p ∈ cover g h, |h*TubeLap.drift g h p| ≤ L
  second : ∀ p ∈ cover g h, |factor g h p*h*g.curvature p.1| ≤ L

lemma dx_factor (hg : g.Admissible) (h : ℝ) (p : Pt) :
    dx (factor g h) p = deriv g.curvature p.1 * (h*p.2) := by
  have hd := ((SectionCut.curvature_reg hg).smooth.differentiable (by simp) p.1).hasDerivAt
  exact (((hd.mul_const h).mul_const p.2).const_add 1).deriv.trans (mul_assoc ..)

lemma coefficients (hg : g.Admissible) :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ h ∈ Ioc (0:ℝ) 1, Coefficients g h d L := by
  obtain ⟨d,hd,hb⟩ := factor_lower hg
  obtain ⟨A,hA,ha⟩ := (SectionCut.curvature_reg hg).bounds 0
  obtain ⟨B,hB,hb'⟩ := (SectionCut.curvature_reg hg).bounds 1
  simp only [iteratedDeriv_zero] at ha
  simp only [iteratedDeriv_one] at hb'
  have hr := hg.tubular.1
  refine ⟨d^2,B*g.r₀/d+2*A,by positivity,by positivity,fun h hh => ⟨?_,?_,?_,?_⟩⟩
  · exact fun p hp => pow_le_pow_left₀ hd.le (hb h p hp) 2
  · intro p hp
    exact (pow_le_pow_left₀ (factor_pos hg hp).le (factor_upper hg hp).le 2).trans_eq
      (by norm_num)
  · intro p hp
    rw [abs_mul,abs_of_pos hh.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans
    rw [TubeLap.drift,dx_factor hg,abs_div,abs_mul,abs_of_pos (factor_pos hg hp)]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul (hb' _) (le_of_lt (show |h*p.2| < g.r₀ from hp)) (abs_nonneg _) hB.le)
      hd (hb _ _ hp)).trans (le_add_of_nonneg_right (by positivity))
  intro p hp
  rw [abs_mul,abs_mul,abs_of_pos (factor_pos hg hp),abs_of_pos hh.1]
  exact (mul_le_mul ((mul_le_of_le_one_right (factor_pos hg hp).le hh.2).trans
    (factor_upper hg hp).le) (ha _) (abs_nonneg _) (by norm_num)).trans
    (le_add_of_nonneg_left (by positivity))

end Tangential.ModePeak
