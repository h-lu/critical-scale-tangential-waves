module
public import Proofs.Layer.Curve

@[expose] public noncomputable section
namespace Tangential.Wall.Layer
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Rates
variable {g : Geometry} {ι : Type*}

/-- The compact tube that includes both edges of the layer region. -/
def tubeSet (g : Geometry) := g.closed ∩ {x | g.distCurve x ≤ g.r₀}

lemma tube_compact (hg : g.Admissible) : IsCompact (tubeSet g) :=
  hg.compact.inter_right (isClosed_le (Decay.distance_cont hg) continuous_const)

lemma tube_inside (hg : g.Admissible) : tubeSet g ⊆ g.Ω := by
  obtain ⟨_,R,hR,hs,h⟩ := hg.tubular
  intro x hx
  obtain ⟨y,r,hr,rfl⟩ := h x (lt_of_le_of_lt hx.2 hR)
  exact (hs y r hr).1

lemma tube_valid (hg : g.Admissible) (y : ℝ) {r : ℝ} (hr : |r| < g.r₀) :
    g.tube y r ∈ tubeSet g ∧ Real.sign (g.q (g.tube y r)) = Real.sign r := by
  obtain ⟨_,_,hR,hs,_⟩ := hg.tubular
  obtain ⟨ho,hd,he,_⟩ := hs y r (hr.trans hR)
  exact ⟨⟨subset_closure ho,hd.trans_le hr.le⟩,he⟩

namespace Model
variable {b : Model ι} {n : ℕ} {F : ι → Field}

lemma track_pull (hg : g.Admissible) (ho : tubeSet g ⊆ b.O)
    (hf : Higher b.Bound n F) : b.Track g.r₀ n (b.pull g F) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨M,hM,hl⟩ := hf.2 _ ho (tube_compact hg)
    refine ⟨fun i r => (hf.1 _).comp (b.path_smooth hg i r),M,hM,?_⟩
    unfold Holds at hl
    filter_upwards [hl] with t ht i hi r hr y
    exact ht i hi (b.path g i r y) (by rw [b.path_eq];exact (tube_valid hg _ hr).1)
  | succ n ih =>
    refine ⟨ih hf.1,?_⟩
    rw [b.chain hg hf.base.1]
    obtain ⟨hx,hy⟩ := speed_bound b hg n
    exact ((ih hf.2.1).mul hx).add ((ih hf.2.2).mul hy)

lemma track_D (hg : g.Admissible) (ho : tubeSet g ⊆ b.O) (hf : ∀ i, ContDiff ℝ ∞ (F i))
    (hd : Higher b.Bound n (fun i => dx (F i)) ∧ Higher b.Bound n (fun i => dy (F i))) :
    b.Track g.r₀ n (b.D (b.pull g F)) := by
  rw [b.chain hg hf]
  obtain ⟨hx,hy⟩ := speed_bound b hg n
  exact ((track_pull hg ho hd.1).mul hx).add ((track_pull hg ho hd.2).mul hy)

end Model

end Tangential.Wall.Layer
