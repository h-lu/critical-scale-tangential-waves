module
public import Proofs.CapLimit.Trace

/-! Passage of the differentiated phase data to the leading coefficients at the moving center. -/
@[expose] public noncomputable section
namespace Tangential.CapSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild PhasePath PhaseOrbit PhaseDisk CapOrbit CapDrift Wall.Blowup

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {p q : PhasePath.Point} {α β K D B C e R L ε I₁ : ℝ} {u v f F G : Field}
    {X Y z : Pt} {i j k m : ℕ} {z₀ : ℝ → Pt} {T J η θ : ℝ} {w : ℕ → View d a D}

open PhaseInterior PhaseSection PhaseBracket PhaseFlux
open PhaseDecay hiding wave

def lead (d : Built g c A I₀) (p q : Point) : Pair :=
  (step q (d.coeff.u 0) p,step q (d.coeff.v 0) p)

def View.col (w : View d a D) (q : Point) := column d w.h w.center q

lemma View.col_cont (w : View d a D) (q : Point) :
    Continuous (w.col q).1 ∧ Continuous (w.col q).2 :=
  ⟨((profile d w.path.valid).next q).param.base.normal_cont (zone_patch d w.center_mem),
   ((momentum d w.path.valid).next q).param.base.normal_cont (zone_patch d w.center_mem)⟩

namespace Limit
variable (H : Limit w s y I α)
include H

lemma step_limit {U : ℝ → Data} {V : Data}
    (hu : PhaseLine.Uniform (PhaseInterior.patch g c) I₀ 0 U) (hv : Family (PhaseInterior.patch g c) V)
    (he : PhaseLine.Uniform (PhaseInterior.patch g c) I₀ 1 (U - fun _ => V)) (q : Point) (r : ℝ) :
    Tendsto (fun j => step q (U (w j).h) (w j).center r) atTop
      (𝓝 (step q V (1,y,polar I α) r)) := by
  obtain ⟨C,_,hc⟩ := CapSpace.rapid (he.next q)
  have hb : Tendsto (fun j => step q (U (w j).h) (w j).center r - step q V (w j).center r)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun j => C*(w j).h*CapSpace.weight r) ?_ (by
      simpa using (H.small_h.const_mul C).mul_const (CapSpace.weight r))
    filter_upwards [H.small.eventually hc,H.small.eventually hu.family] with j hj ht
    rw [Real.norm_eq_abs,← PhaseBracket.subtract ht hv (hu.cover (w j).center_mem)]
    simpa only [pow_one,Pi.sub_apply] using! hj _ (w j).center_mem r
  have ht := ((hv.next q).param.base.smooth _ (hu.cover (CapEmbed.disk H.act y α)) r).continuousAt
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hb.add (ht.tendsto.comp H.center)

lemma columns (q : Point) (r : ℝ) :
    Tendsto (fun j => ((w j).col q).1 r) atTop (𝓝 ((lead d (1,y,polar I α) q).1 r)) ∧
    Tendsto (fun j => ((w j).col q).2 r) atTop (𝓝 ((lead d (1,y,polar I α) q).2 r)) := by
  refine ⟨H.step_limit (position d) (narrow (d.coeff.regular d.act d.geo 0)) ?_ q r,
          H.step_limit (conjugate d) (narrow (d.coeff.momentum d.act d.geo 0)) ?_ q r⟩
  · simpa only [polU,PhaseStep.trunc_zero] using! (CapSpace.comparison d).2
  simpa only [polV,PhaseStep.trunc_zero] using! mov d 0

end Limit

end Tangential.CapSample
