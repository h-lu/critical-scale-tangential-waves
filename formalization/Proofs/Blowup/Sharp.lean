module
public import Proofs.Blowup.Centers

@[expose] public noncomputable section
namespace Tangential.Wall.Blowup
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

open Tangential.Geometry
variable {g : Geometry} {A : ℝ → Field} {c : Cells} {a B C ε : ℝ}

theorem sharp (hg : g.Admissible) (hr : c.Reduction) (ha : c.AmplitudeBound)
    (hC : 0 < C) (hs : Small fun h => Selected g A h a C)
    (hB : 0 < B) (hε : 0 < ε) :
    Small fun h => ∀ u, g.BoundedLayer A B h u →
      g.supNorm (deficit A h u) ≤ g.Bmax c + ε := by
  obtain ⟨d,D,hd,_,he⟩ := Decay.localized hg hs hB
  apply small_iff.mpr
  by_contra hn
  have hf := (not_eventually.mp hn).and_eventually ((small_iff.mp hs).and (small_iff.mp he))
  obtain ⟨H,hH,hb⟩ := frequently_iff_seq_forall.mp hf
  have hsel (n) := (hb n).2.1
  have hbad (n) : ∃ u, g.BoundedLayer A B (H n) u ∧ g.Bmax c + ε <
      g.supNorm (deficit A (H n) u) := by
    simpa only [not_forall,exists_prop,not_le] using (hb n).1
  choose U hU hmax using hbad
  choose X hX ht hm using fun n => Decay.max_deficit (hsel n).toPositive (hU n).1
  have hlo (n) := (hmax n).trans_eq (ht n).symm
  have hne (n) : ¬ g.equal (U n) (A (H n)) := by
    intro heq
    have h := (add_pos (Bmax_pos hg ha) hε).trans (hlo n)
    rw [deficit,heq (hX n),sub_self,zero_div] at h
    exact lt_irrefl _ h
  have loc (n) := Decay.maximum_location (hsel n) (hU n) (hne n) (hX n) (hm n) hd
    ((hb n).2.2 _ (hU n) _ (hX n))
  obtain ⟨σ,y,t,_,b⟩ := centers hg (fun n => (hsel n).hp) hH hX loc
  exact (lt_add_of_pos_right (g.Bmax c) hε).not_ge
    (pair_bound (U:=U ∘ σ) (V:=A ∘ H ∘ σ) b hr ha (add_pos hC hB) hC
      (fun _ => (hU _).1) (fun _ => Decay.difference (hsel _) (hU _))
      (fun _ => (hsel _).sol) (fun _ => (hsel _).size) (fun _ => (hlo _).le))

theorem localization (hg : g.Admissible) (hr : c.Reduction) (ha : c.AmplitudeBound)
    (hp : 0 < a) (hC : 0 < C) (hs : Small fun h => Selected g A h a C) :
    g.Localization c A := by
  refine ⟨⟨a,hp,small_iff.mpr ?_⟩,fun _ hB =>
    ⟨Decay.localized hg hs hB,Layer.bounded hg hC hs hB,fun _ => sharp hg hr ha hC hs hB⟩⟩
  filter_upwards [small_iff.mp hs] with h hh _ hu hne
  exact hh.away hu hne

end Tangential.Wall.Blowup
