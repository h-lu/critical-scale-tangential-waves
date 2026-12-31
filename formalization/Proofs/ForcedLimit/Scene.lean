module
public import Proofs.ForcedLimit.Run

/-! A diagonal limit at a sequence of marked peaks, in the same units as the growth theorem. -/
@[expose] public noncomputable section
namespace Tangential.ForcedLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open ForcedPeak ModeChart ModeScale ModeIntegral ModeWindow ModeCompact TubeMeasure
open Wall.Blowup Reflection Deformation ModeAxis ModeWeight

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B L K h ε m y t s ρ a : ℝ}
  {P : Wall.Layer.Patch g} {b : ModePeak.Bounds L} {σ ξ : Line}
  {H M Y Z D : Steps} {T : ℕ → Line} {Q X : ℕ → Pt} {N : ℕ → ℕ}
  {U F G V R₀ : Solutions} {f u W R v r φ : Field} {p : Pt}


def observed (P : Wall.Layer.Patch g) (ρ : ℝ) (H : Steps) (F : Solutions) (Q : ℕ → Pt) :=
  waves P ρ H (base Q) (inverse g H F Q) F

structure Scene (g : Geometry) (c : Cells) (A : ℝ → Field) (B : ℝ) (H : Steps)
    (U V F R₀ : Solutions) (ξ : Line) (M : Steps) {L : ℝ} (b : ModePeak.Bounds L)
    (σ : Line) (T : ℕ → Line) (Q : ℕ → Pt) (K : ℝ) (P : Wall.Layer.Patch g)
    (y s : ℝ) (W f : Field) : Prop extends Run g c A B H U V F R₀ ξ M b σ T Q K where
  point : Tendsto (base Q) atTop (𝓝 y)
  normal : Tendsto (fun n => (Q n).2) atTop (𝓝 s)
  cell : LocalSmooth (TubeLimit.seen g A H (base Q) U) W
  first : First (observed P (g.b c y) H F Q) f

namespace Run
variable (e : Run g c A B H U V F R₀ ξ M b σ T Q K)
include e

theorem extract (P : Wall.Layer.Patch g) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∃ y s W f, Scene g c A B (H ∘ N) (U ∘ N) (V ∘ N)
      (F ∘ N) (R₀ ∘ N) ξ (M ∘ N) b σ (T ∘ N) (Q ∘ N) K P y s W f := by
  obtain ⟨i,hi,y,s,hy,hs⟩ := e.locations
  have r := e.subseq hi
  obtain ⟨j,hj,W,hw,_⟩ := TubeLimit.extract r.geo r.upper r.size r.sequence hy
  have d := center_subseq (r.center hy) hj
  have t := r.subseq hj
  obtain ⟨k,hk,f,hf⟩ := ForcedPeak.extract P d t.control
  have a := t.subseq hk
  have ht := (hj.comp hk).tendsto_atTop
  refine ⟨i ∘ j ∘ k,hi.comp (hj.comp hk),y,s,W,dilate f (g.b c y)⁻¹,a,
    hy.comp ht,hs.comp ht,SmoothLimit.subseq hw hk.tendsto_atTop,?_⟩
  exact dilate_first hf (fun n => ((a.control n).window_smooth P).differentiable (by simp)) _

end Run

namespace Scene
variable (e : Scene g c A B H U V F R₀ ξ M b σ T Q K P y s W f)
include e

lemma unit : 0 < g.b c y := positive e.geo e.planar.1 y

lemma focus : TubeLimit.Center g H (base Q) y := e.center e.point

lemma matched : Matched (c.U W) :=
  (e.sections.2.2 id strictMono_id y (base Q) e.point W e.cell).1

lemma ambient : Ambient (g.b c y) H (observed P (g.b c y) H F Q) f :=
  ForcedPeak.ambient P e.sequence.1 e.unit e.control e.first

lemma at_peak : f (g.b c y*s,0) = 1 := by
  have ht := e.first.value _ _ ((e.normal.const_mul (g.b c y)).prodMk_nhds
    (tendsto_const_nhds (x:=(0:ℝ))))
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => ?_)
  change 1 = dilate (ModeWindow.normalized P H F Q n) (g.b c y)⁻¹ (g.b c y*(Q n).2,0)
  rw [dilate,inv_mul_cancel_left₀ e.unit.ne',mul_zero,e.normalizes P]

lemma nonzero : f ≠ 0 := fun h => zero_ne_one (by simpa only [h,Pi.zero_apply] using e.at_peak)

lemma linearized (hv : Follows (potentials g (g.b c y) H (base Q) V)
    (Deformation.potential c W)) : ∃ R, ModeReverse.Limit c W R 1 f := by
  obtain ⟨hm,R,hR,ht⟩ := e.sections.2.2 id strictMono_id y (base Q) e.point W e.cell
  have h := ModeAxis.tests e.focus e.unit e.step e.setup e.sections b.Cpos
    (fun n => (e.peaks n).trial.walls) e.reg ht hv
    (ModeWeak.continuous_potential (ModeWeak.coefficients e.planar hm hR).1)
  exact ⟨R,frozen e.planar hm hR e.focus e.unit e.control
    (e.sequence.1.mono_right nhdsWithin_le_nhds) e.quiet h e.first e.nonzero⟩

end Scene

end Tangential.ForcedLimit
