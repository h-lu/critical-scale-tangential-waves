module
public import Proofs.PhaseAverage.Estimate

/-! Returning to the slab average and preserving all Cartesian derivative bounds. -/
@[expose] public noncomputable section
namespace Tangential.PhaseAverage
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseBound

open PhasePath PhaseOrbit PhaseInterior PhaseBuild PhaseLine
open PhaseDecay hiding wave
variable {g : Geometry} {c : Cells} {A : ℝ → Field}
  {I ρ y s t a R : ℝ} {q : KPoint} {x : WPoint} {Z : Pt} {n m : ℕ}
  {U : Set Point} {u v : Data} {p : Point} {f : Profile}

variable {V W : ℝ → Data} {d : Built g c A I}

def rotationAverage := avg tau sweepL (fun _ => tau⁻¹)

lemma sweep_motion (ho : IsOpen U) (hs : Stable U) : Motion U tau sweepL := by
  refine ⟨ho,continuous_clm_apply.mpr fun p => ?_,fun r _ p hp => hs p hp r⟩
  change Continuous (sweep p)
  unfold sweep PhaseGraph.spin
  fun_prop

lemma in_zone (hp : p ∈ zone I) (r : ℝ) : sweep p r ∈ zone I :=
  ⟨hp.1,by simpa only [sweep,PhaseGraph.spin_act] using hp.2⟩

lemma mean_total (hs : Stable U) (hu : Family U u) (hv : Family U v) (hp : p ∈ U) :
    mean u v p = rotationAverage (total (u*v)) p := by
  have hi : Integrable (fun z => wave u p z * wave v p z)
      (volume.restrict (region (some tau))) := (wave_core hs hu hp).l2.integrable_mul (wave_core hs hv hp).l2
  rw [measure_region] at hi
  rw [mean,pair,measure_region,integral_prod_symm _ hi,rotationAverage,avg,
    integral_const_mul,div_eq_inv_mul]
  rfl

lemma mean_bounds (hs : Stable U) (hv : PhaseLine.Uniform U I n V)
    (hw : PhaseLine.Uniform U I m W) :
    Bounded (PhaseWindow.disk I) (n+m) (fun t => mean (V t) (W t)) := by
  obtain ⟨_,hh⟩ := hv.family.exists
  have hb : PhaseLine.Uniform U I (n+m) (V*W) :=
    ⟨hv.cover,(hv.family.and hw.family).mono (fun _ ht => ht.1.mul ht.2),hv.decay.mul hw.decay⟩
  have he := bounded (sweep_motion hh.opened hs) (fun _ => hv.cover)
    (fun _ r _ p hp => in_zone hp r) (continuous_const (y:=tau⁻¹))
    (hb.family.mono fun _ ht => total_smooth ht.param) hb.bound
  refine he.congr ?_
  filter_upwards [hv.family,hw.family] with t h₁ h₂ p hp
  filter_upwards [hh.opened.mem_nhds (hv.cover hp)] with q hq
  exact (mean_total hs h₁ h₂ hq).symm

end Tangential.PhaseAverage
