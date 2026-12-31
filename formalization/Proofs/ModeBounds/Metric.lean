module
public import Proofs.ModeBounds.Fast

/-! A smooth bounded extension of the metric and its logarithmic derivative on the full support band. -/
@[expose] public noncomputable section
namespace Tangential.ModeBounds
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource TubeWeak ReflectLift Rates ModeDecay
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s : ℝ} {f r R V : Field}
  {l : Steps} {F G H U T W : Solutions} {A : ℝ → Field} {cell : Cells}

open SectionBlend SectionCut

def dev (g : Geometry) (h : ℝ) : Field :=
  fun p => g.curvature (h*p.2) * (2*√h) * SectionCut.clip (√h/2*p.1)

def stretch (g : Geometry) (h : ℝ) : Field := fun p => 1 + dev g h p
def turn (g : Geometry) (h : ℝ) : Field :=
  fun p => dy (stretch g h) p * (stretch g h p)⁻¹

structure SmallStep (g : Geometry) (h : ℝ) : Prop where
  pos : 0 < h
  le : h ≤ 1
  root : 2*√h ≤ 1
  small : ∀ p, |dev g h p| ≤ 1/2

lemma small_step (hg : g.Admissible) : ∀ᶠ h in 𝓝[>] (0:ℝ), SmallStep g h := by
  obtain ⟨C,hC,hb⟩ := (curvature_reg hg).bounds 0
  simp only [iteratedDeriv_zero] at hb
  have ht : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr := ht.const_mul 2
  have hd := (hr.const_mul C).mul_const 4
  simp only [mul_zero,zero_mul] at hr hd
  filter_upwards [Wall.Jet.small_one,hr.eventually (ge_mem_nhds one_pos),
    hd.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with h hh hv hm
  refine ⟨hh.1,hh.2,hv,fun p => ?_⟩
  rw [dev,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*√h by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb _) (by positivity))
    (SectionCut.clip_bound _) (abs_nonneg _) (by positivity)).trans hm

lemma stretch_eq (hh : 0 < h) {p : Pt} (hp : p.1 ∈ band h) :
    stretch g h p = factor g h (point h p) := by
  have he := (le_div_iff₀ (sqrt_pos.mpr hh)).mp (show |p.1| ≤ 2/√h from abs_le.mpr hp)
  have ht : |√h/2*p.1| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ √h/2 by positivity)]
    linarith
  simp only [stretch,dev,SectionCut.clip_eq ht,factor,point]
  linear_combination g.curvature (h*p.2)*p.1 * (sq_sqrt hh.le)

lemma turn_eq (hg : g.Admissible) (hh : 0 < h) {p : Pt} (hp : p.1 ∈ band h) :
    turn g h p = h * TubeLap.drift g h (point h p) := by
  have hv : dy (stretch g h) p = dy (fast h (factor g h)) p :=
    congrArg (fun f : Line => deriv f p.2) (show
      (fun t => stretch g h (p.1,t)) = fun t => fast h (factor g h) (p.1,t)
      from funext fun _ => stretch_eq hh hp)
  rw [turn,hv,dy_fast (factor_smooth hg h),stretch_eq hh hp,TubeLap.drift,
    Pi.smul_apply,smul_eq_mul,fast,Function.comp_apply,div_eq_mul_inv,mul_assoc]

end Tangential.ModeBounds
