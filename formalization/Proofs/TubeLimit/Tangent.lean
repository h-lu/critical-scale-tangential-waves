module
public import Proofs.TubeLimit.Extension

/-! The derivative of the tube map identifies the moving Cartesian origin and tangent plane. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry

variable {g : Geometry} {h a : Steps} {y : ℝ}

def tangent (g : Geometry) (y : ℝ) (p : Pt) : Pt :=
  (third (g.κ y))⁻¹ • (p.2 • deriv g.γ y + p.1 • g.normal y)

def offset (g : Geometry) (h a : Steps) (n : ℕ) (p : Pt) : Pt :=
  (h n)⁻¹ • (site g h a n p - g.γ (a n))

namespace Center
variable (s : Center g h a y)
include s

lemma positive (n : ℕ) : 0 < width g h a n := div_pos (s.pos n) (third_pos (s.geo.pos _))

lemma line_limit {f : Line} (hf : ContDiff ℝ ∞ f) (z : ℝ) :
    Tendsto (fun n => (f (a n + width g h a n*z)-f (a n))/width g h a n) atTop
      (𝓝 (deriv f y*z)) := by
  have hx : Tendsto (fun n => (a n,(0:ℝ))) atTop (𝓝 (y,0)) :=
    s.center.prodMk_nhds tendsto_const_nhds
  have hw := tendsto_nhdsWithin_iff.mpr
    ⟨s.narrow,Eventually.of_forall (fun n => show width g h a n ∈ Ioi 0 from s.positive n)⟩
  have he := Blowup.tangent_limit (contDiff_line hf) hx hw s.positive (z,0)
  rw [Wall.gradient_apply ((contDiff_line hf).differentiable (by simp) _)] at he
  simpa only [grad,dot2,dy_line,Pi.zero_apply,zero_mul,add_zero,dx_line,Blowup.move,Prod.fst_add,
    Prod.smul_fst,smul_eq_mul,liftLine] using he

lemma curve_limit (z : ℝ) :
    Tendsto (fun n => (width g h a n)⁻¹ • (g.γ (a n + width g h a n*z)-g.γ (a n)))
      atTop (𝓝 (z • deriv g.γ y)) := by
  have ht := (s.geo.smooth.differentiable (by simp) y).hasDerivAt
  have h₁ := s.line_limit s.geo.smooth.fst z
  have h₂ := s.line_limit s.geo.smooth.snd z
  have hu : HasDerivAt (fun t => (g.γ t).1) (deriv g.γ y).1 y :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y ht
  have hv : HasDerivAt (fun t => (g.γ t).2) (deriv g.γ y).2 y :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y ht
  rw [hu.deriv] at h₁
  rw [hv.deriv] at h₂
  rw [mul_comm (deriv g.γ y).1 z] at h₁
  rw [mul_comm (deriv g.γ y).2 z] at h₂
  simpa only [div_eq_inv_mul] using! h₁.prodMk_nhds h₂

lemma tangent_limit (p : Pt) :
    Tendsto (fun n => offset g h a n p) atTop (𝓝 (tangent g y p)) := by
  have ha : Tendsto (fun n => a n + width g h a n*p.2) atTop (𝓝 y) := by
    simpa using s.center.add (s.narrow.mul_const p.2)
  have hn := (s.geo.frame.normal_smooth.continuous.tendsto y).comp ha
  refine (s.ratio.smul ((s.curve_limit p.2).add (hn.const_smul p.1))).congr fun n => ?_
  simp only [offset,site,Function.comp_apply,tube,← smul_smul,smul_add,smul_sub,
    smul_inv_smul₀ (s.positive _).ne']
  module

lemma based (n : ℕ) (p : Pt) :
    Blowup.move (g.γ (a n)) (h n) (offset g h a n p) = site g h a n p := by
  rw [offset,Blowup.move,smul_inv_smul₀ (s.pos n).ne']; abel

end Center

end Tangential.TubeLimit

