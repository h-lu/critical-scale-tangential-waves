module
public import Proofs.ModeBounds.Source

/-! A quadratic upper test in a unit disk in the two fast variables. -/
@[expose] public noncomputable section
namespace Tangential.ModePeak
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open TubeMeasure Reflection TubeSource ReflectLift ModeDecay ModeBounds
open _root_.Tangential.Geometry

variable {g : Geometry} {h c C η a b K y s M L N d : ℝ} {f r R V : Field} {p z : Pt}
  {w : Deformation.Double}

lemma coordinates (hz : rad2 p z ≤ 1) : |z.1-p.1| ≤ 1 ∧ |z.2-p.2| ≤ 1 := by
  unfold rad2 at hz
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [hz,sq_nonneg (z.1-p.1),sq_nonneg (z.2-p.2),
    sq_nonneg (z.1-p.1+1),sq_nonneg (z.1-p.1-1),sq_nonneg (z.2-p.2+1),sq_nonneg (z.2-p.2-1)]

lemma extreme (hf : ContDiff ℝ ∞ f) (hm : IsLocalMax f z) :
    dx f z = 0 ∧ dy f z = 0 ∧ dx (dx f) z ≤ 0 ∧ dy (dy f) z ≤ 0 := by
  have hx : ContinuousAt (fun t => (t,z.2)) z.1 := by fun_prop
  have hy : ContinuousAt (fun t => (z.1,t)) z.2 := by fun_prop
  exact ⟨IsLocalMax.deriv_eq_zero (hx.eventually hm),IsLocalMax.deriv_eq_zero (hy.eventually hm),
    d2_nonpos (hf.continuous.continuousAt.comp hx) (hx.eventually hm),
    d2_nonpos (hf.continuous.continuousAt.comp hy) (hy.eventually hm)⟩

structure Contact (f : Field) (p z : Pt) (C : ℝ) : Prop where
  disk : rad2 p z ≤ 1
  large : 1 ≤ f z
  first : |dx f z| ≤ 2*C
  second : |dy f z| ≤ 2*C
  normal : dx (dx f) z ≤ 2*C
  tangent : dy (dy f) z ≤ 2*C

lemma contact (hf : ContDiff ℝ ∞ f) (hp : f p = 1) (hC : 0 < C)
    (hb : ∀ z, rad2 p z ≤ 1 → f z ≤ C) : ∃ z, Contact f p z C := by
  let F := f - C • rad2 p
  have hr : ContDiff ℝ ∞ (C • rad2 p) := (smooth_rad2 p).const_smul C
  have hs : ContDiff ℝ ∞ F := hf.sub hr
  have h₀ : p ∈ {x | rad2 p x ≤ 1} := by simp
  obtain ⟨z,hz,hm⟩ := (compact_rad2 p 1).exists_isMaxOn ⟨p,h₀⟩ hs.continuous.continuousOn
  have he : 1 ≤ f z - C * rad2 p z := by simpa [F,hp] using hm h₀
  have ht : rad2 p z < 1 := by
    nlinarith only [he,hb _ hz,hC]
  have hn : {x | rad2 p x ≤ 1} ∈ 𝓝 z :=
    ((smooth_rad2 p).continuous.tendsto z) (ge_mem_nhds ht)
  obtain ⟨hx,hy,hxx,hyy⟩ := extreme hs (hm.isLocalMax hn)
  have diff {u : Field} (hu : ContDiff ℝ ∞ u) := hu.differentiable (by simp)
  have rx : dx (dx (rad2 p)) z = 2 := by rw [dx_rad2,dx]; simp
  have ry : dy (dy (rad2 p)) z = 2 := by rw [dy_rad2,dy]; simp
  unfold F at hx hy hxx hyy
  rw [dx_sub (diff hf) (diff hr),dx_sub (diff (dx_smooth hf)) (diff (dx_smooth hr)),
    Pi.sub_apply,dx_smul,dx_smul,Pi.smul_apply,smul_eq_mul,rx] at hxx
  rw [dy_sub (diff hf) (diff hr),dy_sub (diff (dy_smooth hf)) (diff (dy_smooth hr)),
    Pi.sub_apply,dy_smul,dy_smul,Pi.smul_apply,smul_eq_mul,ry] at hyy
  rw [dx_sub (diff hf) (diff hr),Pi.sub_apply,dx_smul,Pi.smul_apply,smul_eq_mul,dx_rad2] at hx
  rw [dy_sub (diff hf) (diff hr),Pi.sub_apply,dy_smul,Pi.smul_apply,smul_eq_mul,dy_rad2] at hy
  obtain ⟨ha,hb'⟩ := coordinates hz
  refine ⟨z,hz,by linarith only [he,mul_nonneg hC.le (rad2_nonneg p z)],?_,?_,
    by linarith only [hxx],by linarith only [hyy]⟩
  · rw [sub_eq_zero.mp hx,abs_mul,abs_of_pos hC,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith only [mul_le_mul_of_nonneg_left ha hC.le]
  rw [sub_eq_zero.mp hy,abs_mul,abs_of_pos hC,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith only [mul_le_mul_of_nonneg_left hb' hC.le]

end Tangential.ModePeak
