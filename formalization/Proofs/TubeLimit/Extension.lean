module
public import Proofs.TubeLimit.Samples

/-! All-order smooth compactness of the actual scaled deficits at fixed or moving centers. -/
@[expose] public noncomputable section
namespace Tangential.TubeLimit
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall Wall.Blowup Rates SmoothLimit _root_.Tangential.Geometry
open Wall.Layer

variable {g : Geometry} {h a : Steps} {y B C : ℝ} {A : ℝ → Field} {u : Solutions}

def seen (g : Geometry) (A : ℝ → Field) (h a : Steps) (u : Solutions) : ℕ → Field :=
  fun n => g.Scaled A (h n) (u n) (a n)

namespace Sampled
variable (s : Sampled g A h a u y B C)
include s

lemma extend : ∃ F : ℕ → Field, Bounded F ∧ Agreement F (seen g A h a u) := by
  obtain ⟨b⟩ := patch_exists s.geo
  let a' (n : ℕ) := (twoThirds (g.κ (a n)))⁻¹
  have ht : Tendsto a' atTop (𝓝 ((twoThirds (g.κ y))⁻¹)) :=
    s.strength.inv₀ (twoThirds_pos (s.geo.pos y)).ne'
  refine ⟨_,(s.bounded b).scale ht,fun R hR => ?_⟩
  filter_upwards [s.nearby R hR] with n hn p hp
  filter_upwards [hn p hp] with x hx
  change a' n * s.diff b n (path g h a n x) = deficit A (h n) (u n) (site g h a n x) / _
  rw [s.diff_value b hx,div_eq_inv_mul]

theorem smooth {W : Field} (hv : Points (seen g A h a u) W) :
    LocalSmooth (seen g A h a u) W := by
  obtain ⟨F,hF,he⟩ := s.extend
  exact he.congr (hF.limit (fun x => (hv x).congr' (he.point x).symm))

lemma subseq {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Sampled g A (h ∘ σ) (a ∘ σ) (u ∘ σ) y B C :=
  ⟨⟨s.geo,fun _ => s.pos _,s.small.comp hσ,s.center.comp hσ⟩,s.Cpos,s.Bpos,
    fun _ => s.one _,fun _ => s.upper _,fun _ => s.size _,fun _ => s.layer _⟩

lemma focus : Focus g h (g.γ ∘ a) y 0 := by
  refine ⟨s.geo,s.pos,s.small,(s.geo.smooth.continuous.tendsto _).comp s.center,?_⟩
  simp only [Function.comp_apply,s.geo.vanishes,zero_div]
  exact tendsto_const_nhds

end Sampled

end Tangential.TubeLimit

