module
public import Proofs.Decay.Exponential

@[expose] public noncomputable section
namespace Tangential.Wall.Decay
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {h a B C : ℝ} {u : Field}

lemma compare_shield (b : Weight g) (s : Selected g A h a C) (h₁ : h ≤ 1)
    (hB : 0 < B) (hu : g.BoundedLayer A B h u) :
    ∀ x ∈ g.closed, deficit A h u x ≤
      b.shield h (B*Real.exp ((b.K+B)/a+1)) x := by
  let D := B*Real.exp ((b.K+B)/a+1)
  have hD : 0 < D := mul_pos hB (Real.exp_pos _)
  have hw := deficit_solution s.geo s.sol hu.1
  apply s.dom.compare hw.2.1 (classical_of_smooth (b.smooth_shield h D)) hw.2.2.1
    (b.neumann s.geo h D) (div_pos one_pos (sq_pos_of_pos s.hp))
  intro x hx ht
  have hv := (le_abs_self _).trans (hu.2 _ (subset_closure hx))
  have hh : (b.K+B)/a < |g.q x|/h := by
    by_contra! he
    exact ht.not_ge (hv.trans (b.near s.hp hB x (subset_closure hx) he))
  have hf : b.K ≤ 2*g.Bh A h x-deficit A h u x := by
    linarith only [(div_lt_iff₀ s.pos).mp hh,(s.growth _ (subset_closure hx)).1,hv,
      s.pos,hB,b.large]
  have he := hw.2.2.2 x hx
  unfold Geometry.residual at he
  have hn := s.nonneg hu.1 x (subset_closure hx)
  have hl := mul_le_mul_of_nonneg_right b.large (sub_nonneg.mpr ht.le)
  have hs := b.lap_le s.geo s.hp h₁ hD x hx
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos s.hp)]
  linarith only [he,mul_le_mul_of_nonneg_right hf hn,hl,hs]

lemma localized (hg : g.Admissible)
    (hs : Small fun h => Selected g A h a C) (hB : 0 < B) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ Small fun h =>
      ∀ u, g.BoundedLayer A B h u → ∀ x ∈ g.closed,
        deficit A h u x ≤ D * Real.exp (-c * g.distCurve x / h) := by
  obtain ⟨b⟩ := weight hg
  obtain ⟨r,hr,h⟩ := hs
  have hD := mul_pos hB (Real.exp_pos ((b.K+B)/a+1))
  refine ⟨b.a,_,b.pos,hD,min 1 r,lt_min one_pos hr,fun h' hh u hu x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hh.2
  exact (compare_shield b (h _ ⟨hh.1,h₂⟩) h₁.le hB hu x hx).trans (b.tail hh.1 hD x hx)

end Tangential.Wall.Decay
