module
public import Proofs.CapLimit.Phase

/-! Identification of the physical coefficient and of the pointwise Laplacian in the limit. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

namespace Limit
variable (H : Limit w s y I α)
include H

lemma value (x : Pt) : Tendsto (fun j => d.W (w j).h ((w j).loc x)) atTop
    (𝓝 (g.Wpath c 1 y x.1 (g.Kpath c (1,y,I)*x.2+α) I)) := by
  obtain ⟨C,_,hc⟩ := CylNear.profile_close d 0
  have he : Tendsto (fun j => d.W (w j).h ((w j).loc x) - d.coeff.W 0 ((w j).loc x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun j => C*(w j).h) ?_ (by simpa using H.small_h.const_mul C)
    filter_upwards [H.small.eventually hc] with j hj
    simpa only [norm_iteratedFDeriv_zero] using hj _ ((w j).loc_mem x)
  have hv := (d.profile.reg 0 _ (H.site_mem x)).continuousAt.tendsto.comp (H.loc x)
  rw [← d.coeff.leading d.act d.geo d.range.2 (right_mem_Icc.mpr zero_le_one) _ _ _ H.act]
  simpa only [Function.comp_def,sub_add_cancel,zero_add,CylNear.site] using he.add hv

lemma background (x : Pt) :
    Tendsto (fun j => CylPath.bg d (w j).h 1 (x.1,x.2+(w j).t))
      atTop (𝓝 (g.B₀ c.upper y x.1)) := by
  have ha := TubeLimit.expansion (fun j => (w j).path.pos) H.small d.upper.2.2
    (H.along x.2) (tendsto_const_nhds (x:=x.1))
  have ht : Tendsto (fun j => |√(w j).h * x.1|) atTop (𝓝 0) := by
    simpa using (H.small_h.sqrt.mul_const x.1).abs
  apply ha.congr'
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with j hj
  exact (PhaseReference.state d (t:=(w j).h) (x:=((w j).h*(x.2+(w j).t),x.1)) hj).symm

lemma potential (x : Pt) :
    Tendsto (fun j => CylPath.pot d (w j).h 1 (w j).I (w j).δ (x.1,x.2+(w j).t))
      atTop (𝓝 (CylNear.frozen g c 1 y I α x)) := by
  rw [CylNear.frozen,d.geo.path_one]
  exact ((H.background x).sub (H.value x)).const_mul 2

lemma smooth : ContDiff ℝ ∞ (CylNear.frozen g c 1 y I α) := by
  have hs : ContDiff ℝ ∞ (CylNear.site g c 1 y I α) := by unfold CylNear.site polar; fun_prop
  have hh : ContDiff ℝ ∞ (d.coeff.W 0 ∘ CylNear.site g c 1 y I α) :=
    contDiff_iff_contDiffAt.mpr fun p => (d.profile.reg 0 _ (H.site_mem p)).comp p hs.contDiffAt
  have he : CylNear.frozen g c 1 y I α = fun x => 2 * (twoThirds (g.slopePath 1 y) *
      c.upper (third (g.slopePath 1 y)*x.1) - (d.coeff.W 0 ∘ CylNear.site g c 1 y I α) x) := by
    funext x
    rw [CylNear.frozen,Function.comp_apply,CylNear.site,d.coeff.leading d.act d.geo d.range.2
      (right_mem_Icc.mpr zero_le_one) _ _ _ H.act]
  rw [he]
  exact contDiff_const.mul ((contDiff_const.mul
    (d.act.lines.isUpper.smooth.comp (contDiff_const.mul contDiff_fst))).sub hh)

lemma lap_limit (hv : Follows (fun j => (w j).v) f) (x : Pt) :
    Tendsto (fun j => lap (w j).v x) atTop (𝓝 (CylNear.frozen g c 1 y I α x*f x)) := by
  have hc : Tendsto (fun j => (w j).V x) atTop (𝓝 (CylNear.frozen g c 1 y I α x)) := by
    simpa only [View.V,coeff,zero_mul,sub_zero] using! (H.potential x).sub (H.amplitude.mul (hv.point x))
  have he : Tendsto (fun j => lap (w j).v x - (w j).V x*(w j).v x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ H.error
    filter_upwards [H.radius.eventually (eventually_ge_atTop |x.2|)] with j hj
    rw [Real.norm_eq_abs]
    exact (w j).approx x hj
  simpa only [sub_add_cancel,zero_add] using he.add (hc.mul (hv.point x))

end Limit

end Tangential.CapSample
