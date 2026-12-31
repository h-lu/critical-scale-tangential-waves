module
public import Proofs.TubeLimit.Path

/-! Restriction of the uniform Cartesian layer estimates to moving compact sets in the tube. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry
open Wall.Layer

variable {g : Geometry} {h a : Steps} {y C : ℝ}

namespace Center
variable (s : Center g h a y)
include s

lemma inside {K : Set Pt} (hk : IsCompact K) :
    ∀ᶠ n in atTop, ∀ p ∈ K, site g h a n p ∈ tubeSet g := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuous_fst.continuousOn
  have ht : Tendsto (fun n => |width g h a n| * B) atTop (𝓝 0) := by
    simpa using s.narrow.abs.mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds s.geo.tubular.1)] with n hn p hp
  apply (tube_valid s.geo _ (show |width g h a n*p.1| < g.r₀ from ?_)).1
  rw [abs_mul,← Real.norm_eq_abs p.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB p hp) (abs_nonneg _)) hn

lemma nearby (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ p : Pt, mag p ≤ R → ∀ᶠ x in 𝓝 p, site g h a n x ∈ tubeSet g := by
  filter_upwards [s.inside (isCompact_closedBall (0:Pt) (2*R))] with n hn p hp
  have he : ‖p‖ < 2*R := ((norm_le_mag _).trans hp).trans_lt (by linarith)
  filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds he)] with x hx
  exact hn _ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx))

lemma along (b : Patch g) (hC : 0 < C) (i : ℕ → Sample g C) (hi : ∀ n, (i n).h = h n)
    {m : ℕ} {F : Sample g C → Field} (hf : Higher (b.model hC).Bound m F) :
    Higher (Over (path g h a)) m (F ∘ i) := by
  induction m generalizing F with
  | zero =>
    obtain ⟨M,hM,hl⟩ := hf.2 _ b.band (tube_compact s.geo)
    refine ⟨fun n => hf.1 _,fun K hK => ⟨M,hM,?_⟩⟩
    filter_upwards [s.inside hK,s.small.eventually hl] with n hn hm p hp
    refine hm (i n) (hi n) (path g h a n p) ?_
    change (i n).h • _ ∈ _
    rw [hi,s.original]
    exact hn p hp
  | succ m ih => exact ⟨ih hf.1,ih hf.2.1,ih hf.2.2⟩

lemma derivatives (b : Patch g) (hC : 0 < C) (i : ℕ → Sample g C) (hi : ∀ n, (i n).h = h n)
    (k : ℕ) :
    Higher (Over (path g h a)) k (fun n => dx (b.U (i n))) ∧
    Higher (Over (path g h a)) k (fun n => dy (b.U (i n))) :=
  ⟨s.along b hC i hi ((b.model hC).derivatives k).1,
    s.along b hC i hi ((b.model hC).derivatives k).2⟩

end Center

end Tangential.TubeLimit

