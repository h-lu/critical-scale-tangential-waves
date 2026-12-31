module
public import Proofs.Automatic.Drift

@[expose] public noncomputable section
namespace Tangential.Wall.Automatic
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {g : Geometry} {A : ℝ → Field} {a C : ℝ}

structure Outermost (b : Peak g A a C) (x : Pt) : Prop where
  mem : x ∈ g.closed
  low : b.u x ≤ g.p x
  last : ∀ y ∈ g.closed, b.u y ≤ g.p y → |g.q y| ≤ |g.q x|

namespace Peak
variable (b : Peak g A a C)

lemma outer : ∃ x, Outermost b x := by
  let S := {y ∈ g.closed | b.u y ≤ g.p y}
  have hs : IsCompact S := b.geo.compact.of_isClosed_subset
    (b.geo.compact.isClosed.isClosed_le (b.sol.smooth b.geo).continuousOn
      b.geo.smooth_p.continuousOn) (fun _ h => h.1)
  obtain ⟨z,hz,hw⟩ := b.top
  have ht : z ∈ S := ⟨hz,(b.peak_values hz hw).2.1.trans (sub_le_self _ (half_pos b.mp).le)⟩
  obtain ⟨x,hx,he⟩ := hs.exists_isMaxOn ⟨z,ht⟩
    (b.geo.smooth_q.continuousOn.abs.mono (show S ⊆ g.closed from (fun _ h => h.1)))
  exact ⟨x,hx.1,hx.2,fun y hy hl => he (show y ∈ S from ⟨hy,hl⟩)⟩

lemma outer_bound {x} (hx : Outermost b x) : |g.q x| ≤ b.M+C*b.h := by
  obtain ⟨_,_,_,_,ht⟩ := b.data
  have hi : b.p x ≤ b.M := (sub_le_sub_left hx.low _).trans (ht x hx.mem)
  linarith only [hi,(abs_le.mp (b.diff _ hx.mem)).1]

end Peak

namespace Drift
variable (s : Drift g A a C) {X : ℕ → Pt}
include s

lemma near (hX : ∀ n, X n ∈ g.closed)
    (hq : Tendsto (fun n => |g.q (X n)|) atTop (𝓝 0)) :
    Tendsto (fun n => g.distCurve (X n)) atTop (𝓝 0) := by
  obtain ⟨l,hl,hb⟩ := Decay.distance_lower s.geo
  have ht : Tendsto (fun n => |g.q (X n)|/l) atTop (𝓝 0) := by simpa using hq.div_const l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => s.geo.frame.distance_nonneg _) (fun n => (le_div_iff₀' hl).mpr (hb _ (hX n)))

lemma peak_q (hx : ∀ n, X n ∈ g.closed) (hw : ∀ n, (s.b n).w (X n) = 1) :
    Tendsto (fun n => |g.q (X n)|) atTop (𝓝 0) := by
  have ht := (s.small.div_const 2).add (s.zero.const_mul C)
  simp only [zero_div,mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) (fun n => ((s.b n).peak_values (hx n) (hw n)).2.2)

lemma outer_q (hx : ∀ n, Outermost (s.b n) (X n)) :
    Tendsto (fun n => |g.q (X n)|) atTop (𝓝 0) := by
  have ht := s.small.add (s.zero.const_mul C)
  simp only [mul_zero,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) (fun n => (s.b n).outer_bound (hx n))

end Drift

end Tangential.Wall.Automatic
