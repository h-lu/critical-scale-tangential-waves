module
public import Proofs.WaveCut.Span

/-! Ordered comparison via the exact variational counts in the two frozen problems. -/
@[expose] public noncomputable section
namespace Tangential.WaveCut
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open PhaseBuild CylPath CylStrip TubeMeasure WaveTube WaveTrial

variable {g : Geometry} {c : Cells} {A : ℝ → Field} {I₀ ρ h I δ t y s a b r P : ℝ}
    {n : ℕ} {d : Built g c A I₀} {x : Pt} {Z : Pt}

variable {M V f u F G : Field} {C B D T L R e ε l μ γ : ℝ} {p : Pt} {i j : ℕ}

variable {k : ℕ} {m θ : ℝ}


open CylNear

lemma system (z : Circuit d h 1 I n) (hv : Guard d h I δ C) :
    Nonempty (Wall.System g h (state d h I δ)) := by
  apply Wall.system_of_smooth d.geo z.pos
  exact (contDiffOn_const.mul (hv.reg.sub d.geo.2.2.2.2.1)).div_const _

variable (z : Circuit d h 1 I n) (hv : Guard d h I δ C)
  {S : CylForm.System c (g.ell/h) (met d h 1) (pot d h 1 I δ)}
  {U : Wall.System g h (state d h I δ)}
  (w : S.Resolution) (v : U.Resolution)

include z hv w v

lemma lower_transfer (hm : Budget k h l m) (hi : 1 ≤ i) (hl : levels d h 1 I δ i < l) :
    g.eigenvalue h (state d h I δ) i < m := by
  obtain _|i := i
  · omega
  have he : levels d h 1 I δ (i+1) = w.l i := w.level i
  rw [he] at hl
  rw [v.level,← v.below_iff]
  obtain ⟨F,hF,hq⟩ := cylinder_span w hl
  refine ⟨fun j => jet (down g k h (F j)),fun t ht => ?_⟩
  have hd (j : Fin (i+1)) : Differentiable ℝ (down g k h (F j)) :=
    (down_test z k (hF j)).1.differentiable (by simp)
  have hb := down_below z hv S U hm (hq t ht).1 (hq t ht).2
  simp only [map_sum,map_smul] at hb
  rwa [jet_sum _ _ _ hd] at hb

lemma upper_transfer (hm : Budget k h l m) (hi : 1 ≤ i)
    (hl : g.eigenvalue h (state d h I δ) i < l) : levels d h 1 I δ i < m := by
  obtain _|i := i
  · omega
  have he : levels d h 1 I δ (i+1) = w.l i := w.level i
  rw [v.level] at hl
  rw [he,← w.below_iff]
  obtain ⟨F,hq⟩ := domain_span v hl
  refine ⟨fun j => jet (up g k h (F j)),fun t ht => ?_⟩
  have hd (j : Fin (i+1)) : Differentiable ℝ (up g k h (F j)) := by
    have hc := (hq (Pi.single j 1) (by
      intro hh; simpa using congrFun hh j)).1
    rw [Finset.sum_eq_single j] at hc
    · simp only [Pi.single_eq_same,one_smul] at hc
      exact (up_strip z k hc).diff
    · intro a _ ha; rw [Pi.single_eq_of_ne ha,zero_smul]
    simp
  have hb := up_below z hv S U hm (hq t ht).1 (hq t ht).2
  simp only [map_sum,map_smul] at hb
  rwa [jet_sum _ _ _ hd] at hb

end Tangential.WaveCut
