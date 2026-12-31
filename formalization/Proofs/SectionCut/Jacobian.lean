module
public import Proofs.SectionCut.Window

/-! An extension of the square root of the tube Jacobian with controlled derivatives on the whole plane. -/
@[expose] public noncomputable section
namespace Tangential.SectionCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open SectionSample SectionBlend SectionJets Deformation Rates GrowingFlux

variable {g : Geometry} {h : ℝ} {ι : Type*}

def deviation (g : Geometry) (h : ℝ) : Field :=
  fun p => g.curvature (h*p.2) * √h * clip (√h*p.1)
def jac (g : Geometry) (h : ℝ) : Field := fun p => √(1+deviation g h p)

lemma curvature_reg (hg : g.Admissible) : RegularLine g.curvature := by
  have hu := (contDiff_infty_iff_deriv.mp hg.smooth).2
  have hv := (contDiff_infty_iff_deriv.mp hg.frame.normal_smooth).2
  exact periodic_line hg.length ((hu.fst.mul hv.fst).add (hu.snd.mul hv.snd))
    hg.frame.curvature_period

structure Valid (g : Geometry) (h : ℝ) : Prop where
  pos : 0 < h
  le : h ≤ 1
  radius : 2*√h < g.r₀
  small : ∀ p, |deviation g h p| ≤ 1/2

lemma valid (hg : g.Admissible) : ∀ᶠ h in 𝓝[>] (0:ℝ), Valid g h := by
  obtain ⟨C,hC,hb⟩ := (curvature_reg hg).bounds 0
  simp only [iteratedDeriv_zero] at hb
  have ht : Tendsto (fun h : ℝ => √h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha := ht.const_mul 2
  have hd := (ht.const_mul C).mul_const 4
  rw [mul_zero] at ha
  rw [mul_zero,zero_mul] at hd
  filter_upwards [Wall.Jet.small_one,ha.eventually (gt_mem_nhds hg.tubular.1),
    hd.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with h hh hr hm
  refine ⟨hh.1,hh.2,hr,fun p => ?_⟩
  rw [deviation,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg h)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hb _) (sqrt_nonneg _))
    (clip_bound _) (abs_nonneg _) (by positivity)).trans hm

lemma Valid.root (v : Valid g h) : |√h| ≤ 1 := by
  rw [abs_of_nonneg (sqrt_nonneg h),Real.sqrt_le_one]
  exact v.le

lemma Valid.factor (v : Valid g h) {p : Pt} (hp : |√h*p.1| ≤ 1) :
    jac g h p ^ 2 = 1+g.curvature (h*p.2)*h*p.1 := by
  have hl := (abs_le.mp (v.small p)).1
  rw [jac,Real.sq_sqrt (by linarith),deviation,clip_eq hp]
  linear_combination g.curvature (h*p.2)*p.1 * (Real.sq_sqrt v.pos.le)

lemma jac_control (hg : g.Admissible) {a : ι → ℝ} (ha : ∀ i, Valid g (a i)) :
    Control 0 (fun i => jac g (a i)) := by
  have h₁ := (curvature_reg hg).vertical (a:=a) fun i =>
    (abs_of_pos (ha i).pos).trans_le (ha i).le
  have h₂ := constants (fun i => (ha i).root)
  have h₃ := clip_reg.horizontal (fun i => (ha i).root)
  have he : Control 0 (fun i => deviation g (a i)) := (h₁.mul h₂).mul h₃
  apply compose (f:=fun x : ℝ => √(1+x)) he (isCompact_Icc (a:=-(1/2)) (b:=1/2))
    (fun i p => abs_le.mp ((ha i).small p))
  intro x hx
  exact (contDiffAt_const.add contDiffAt_id).sqrt (by dsimp; linarith [hx.1])

end Tangential.SectionCut
