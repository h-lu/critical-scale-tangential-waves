module
public import Proofs.SectionSample.Change

/-! The observed profile at bounded moving offsets has the corresponding translated limit. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

open TubeLimit
variable {g : Geometry} {A : ℝ → Field} {u : Solutions} {h a d b : Steps}
  {y z : ℝ} {W : Field}

lemma moved (hh : Tendsto h atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 y))
    (hd : Tendsto d atTop (𝓝 z)) : Tendsto (a+h*d) atTop (𝓝 y) := by
  simpa only [zero_mul,add_zero] using! ha.add (hh.mul hd)

lemma offset_limit (hg : g.Admissible) (ha : Tendsto a atTop (𝓝 y))
    (hb : Tendsto b atTop (𝓝 y)) (hd : Tendsto d atTop (𝓝 z))
    {p : Pt} {x : ℕ → Pt} (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun n => offset g (a n) (b n) (d n) (x n)) atTop
      (𝓝 (p.1,p.2+scale g y*z)) := by
  have ht : Continuous (scale g) := hg.third_cont
  have hu := (ht.tendsto y).comp ha
  have hv := hu.div ((ht.tendsto y).comp hb) (scale_pos hg y).ne'
  rw [div_self (scale_pos hg y).ne'] at hv
  simpa only [one_mul] using! (hv.mul (continuous_fst.tendsto p |>.comp hx)).prodMk_nhds ((hv.mul (continuous_snd.tendsto p |>.comp hx)).add (hu.mul hd))

lemma translated (hg : g.Admissible) (hh : Tendsto h atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 y)) (hd : Tendsto d atTop (𝓝 z))
    (hv : Across (seen g A h a u) W) :
    Across (seen g A h (a+h*d) u) (shift W (scale g y*z)) := by
  intro σ hσ p x hx
  have hb := moved hh ha hd
  have ht := offset_limit hg (ha.comp hσ) (hb.comp hσ) (hd.comp hσ) hx
  have hu := hv σ hσ _ _ ht
  have hc : Continuous (fun y => twoThirds (g.κ y)) := (hg.smooth_pow _).continuous
  have hn := (twoThirds_pos (hg.pos y)).ne'
  have hr := ((hc.tendsto y).comp (ha.comp hσ)).div ((hc.tendsto y).comp (hb.comp hσ)) hn
  rw [div_self hn] at hr
  have hm := hu.mul hr
  rw [mul_one] at hm
  exact hm.congr fun n => (recenter hg (a (σ n)) (d (σ n)) (x n)).symm

end Tangential.SectionSample
