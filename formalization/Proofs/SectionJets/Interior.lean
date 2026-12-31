module
public import Proofs.SectionJets.Line

/-! Convergence of normalized jets at any nonconstant limit, including a symmetry axis. -/
@[expose] public noncomputable section
namespace Tangential.SectionJets
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation GrowingFlux AxisLimit Rates

variable {c : Cells} {F R : ℕ → Field} {f r : Field}

def slice (r : Field) : Line := fun s => r (s,0)

lemma frame_mode (hf : SmoothRapid f) (hr : Frame f r) : Mode (slice r) := by
  have ha := hr.atlas hf
  refine ⟨⟨ha.smooth.continuous.comp (continuous_fst.prodMk continuous_const),?_⟩,
    (fun s => hr.pos _),by simpa only [slice,sq,proj] using hr.unit 0⟩
  intro b hb
  obtain ⟨g,hg,_,σ,hσ,he⟩ := ha 0
  obtain ⟨C,hC,hb⟩ := hg.decay.2 b hb
  let a := invLength (sectionSq g) 0
  refine ⟨(|a|+1)*C,by positivity,fun _ p => ?_⟩
  change |r (p.1,0)| ≤ _
  rw [he.self_of_nhds,abs_mul,hσ,one_mul,abs_mul,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right one_pos.le) (hb () (p.1,0)) (abs_nonneg _) (by positivity)

lemma at_varying (hc : c.Lines) (hw : ∀ n, PositiveCell c.upper (F n))
    (hr : ∀ n, UnitFrame (F n) (R n)) (hf : PositiveCell c.upper f) (hu : UnitFrame f r)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Converges R (slice r) := by
  have hh := all_jets hc hw
  obtain ⟨a,ha,hb⟩ := hu.aligned 0
  have ht := hc.isUpper.fixed_jet_limit hw hl (.inr hf)
  refine through (a:=a) (frame_mode (SmoothRapid.y (hf.higher hc.isUpper)) hu.toFrame)
    (fun n => SmoothRapid.y ((hw n).higher hc.isUpper)) (fun n => (hr n).toFrame)
    (fun k => (hh (k+1)).2.2) (near (hh 2).2.2 ?_) ?_
  · intro s
    change Tendsto _ _ (𝓝 (a*r (s,0)))
    rw [← ha]
    exact ht 1 (s,0)
  intro he
  obtain ⟨b,hb,he⟩ := hb he
  refine ⟨b,hb,near (hh 3).2.2.2.2 (fun s => ?_)⟩
  change Tendsto _ _ (𝓝 (b*r (s,0)))
  rw [← he]
  exact ht 2 (s,0)

end Tangential.SectionJets
