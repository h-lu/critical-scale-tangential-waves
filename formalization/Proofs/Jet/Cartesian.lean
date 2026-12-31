module
public import Proofs.Jet.SourceDepth

@[expose] public noncomputable section
namespace Tangential.Wall.Jet
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {a C : ℝ}

namespace Chart
variable (b : Chart g)

lemma view_reg (hs : Small fun t => Selected g A t a C) : Reg (b.view A) := by
  filter_upwards [small_iff.mp hs,small_one] with t hs hh y
  rw [b.translate hs hh.2]
  exact Blowup.lens_smooth (b.us (C:=C) ⟨t,A t,hh.2,hs.sol,hs.size⟩) _ _

theorem cartesian (hc : c.Lines) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun t => Selected g A t a C) (n : ℕ) : Depth b.δ n (b.view A) := by
  refine bootstrap ha ?_ (b.solves_view hs) ⟨b.view_reg hs,fun e _ hd k =>
    (b.expansion hc ha hC hs k).prev.shrink hd.le⟩ b.forcing_depth n
  filter_upwards [small_iff.mp hs] with h hs y z hz
  have hx := subset_closure (b.inside (b.ok y h z hs.hp.le hz))
  rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,two_mul,b.view_val hs.hp _ _ hz]
  exact add_le_add (hs.gap _ hx) (hs.gap _ hx)

lemma principal_limit (hc : c.Lines) (ha : 0 < a) (hC : 0 < C)
    (hs : Small fun t => Selected g A t a C) (y : ℝ) (z : Pt) :
    Tendsto (fun h => b.view A h y z) (𝓝[>] 0) (𝓝 (principal g c y z)) := by
  have hf := principal_nice b.geo hc
  have ht := quadratic_step (b.solves_view hs) hf (principal_pde b.geo hc)
  exact (step_control b.positive (half_pos ha) (b.view_positive hc hs)
    (b.view_bound hC hs) hf (b.source 0).moderate ht).limit b.positive y z

end Chart

end Tangential.Wall.Jet
