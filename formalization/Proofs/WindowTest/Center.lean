module
public import Proofs.WindowTest.NoGap

/-! At a nonzero deficit maximum the normalized limiting cell cannot be the upper line. -/
@[expose] public noncomputable section
namespace Tangential.WindowTest
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Wall TubeMeasure
open scoped RealInnerProductSpace

open Blowup
variable {g : Geometry} {c : Cells} {A : ℝ → Field} {B h a C δ y t k : ℝ}
  {H : Steps} {X : ℕ → Pt} {U : Solutions} {u f φ V W ψ : Field}


open _root_.Tangential.Geometry

lemma selected (hg : g.Admissible) (hu : g.Upper c A) :
    ∃ a C, 0 < a ∧ 0 < C ∧ Small fun h => Selected g A h a C := by
  obtain ⟨a,C,ha,hC,h⟩ := hu.1
  refine ⟨a,C,ha,hC,small_iff.mpr ?_⟩
  filter_upwards [small_iff.mp h] with t ht
  have hb := ht.2.2.2.2.1
  refine ⟨⟨hg,ht.1,ha,fun x hx => le_trans ?_ (hb x hx).1⟩,hC,ht.2.2.2.1,hb⟩
  exact le_mul_of_one_le_right ha.le (le_add_of_nonneg_right
    (div_nonneg (abs_nonneg _) ht.1.1.le))

lemma below (hc : c.Planar) (b : Focus g H X y t) (ha : 0 < a)
    (hC : 0 < C) (hs : ∀ n, Selected g A (H n) a C)
    (hb : ∀ n, a ≤ deficit A (H n) (U n) (X n))
    (hl : Follows (scan g H X U) V) :
    scaled b.geo y t V ≠ liftLine c.upper := by
  obtain ⟨σ,W,hσ,hW,hw⟩ := b.profile (U:=A ∘ H) hC
    (fun n => (hs n).sol) (fun n => (hs n).size)
  have he : a ≤ W 0 - V 0 := by
    apply ge_of_tendsto' ((hw.point 0).sub ((hl.point 0).comp hσ.tendsto_atTop))
    intro n
    simp only [Function.comp_apply,scan,Blowup.move,smul_zero,add_zero,← sub_div,
      sub_sub_sub_cancel_right]
    exact hb _
  let p : Pt := (t/twoThirds (g.κ y),0)
  have hz := (Blowup.cap hc.2.1 hc.2.2.1 (hW.matched b.geo) p).1
  intro h
  have hp := sub_nonneg.mp hz
  change scaled b.geo y t W p ≤ liftLine c.upper p at hp
  rw [← h,scaled_value,scaled_value,show mapPoint b.geo y t p = 0 from origin b.geo] at hp
  exact (lt_of_sub_pos (ha.trans_le he)).not_ge
    (le_of_mul_le_mul_left hp (inv_pos.mpr (twoThirds_pos (b.geo.pos _))))

lemma focus_impossible (hc : c.Planar) (b : Focus g H X y t) (ha : 0 < a) (hd : 0 < δ)
    (hC : 0 < C) (hB : 0 < B) (hs : ∀ n, Selected g A (H n) a C)
    (hu : ∀ n, g.BoundedLayer A B (H n) (U n))
    (hb : ∀ n, a ≤ deficit A (H n) (U n) (X n))
    (hm : ∀ n, Miss g (H n) (U n) δ) : False := by
  obtain ⟨σ,V,hσ,hV,hl⟩ := b.profile (U:=U) (add_pos hC hB)
    (fun n => (hu n).1) (fun n => Decay.difference (hs n) (hu n))
  have d := b.subseq hσ.tendsto_atTop
  have hn := below (U:=U ∘ σ) hc d ha hC (fun n => hs (σ n)) (fun n => hb _) hl
  exact no_gap hc.1 (hV.matched b.geo) hn
    (mul_pos (inv_pos.mpr (twoThirds_pos (b.geo.pos y))) hd)
    (gap_limit (U:=U ∘ σ) d hd (fun n => (hu _).1) (fun n => hm _) hl)

theorem existence (hc : c.Planar) (hg : g.Admissible) (hu : g.Upper c A)
    (hB : 0 < B) (hd : 0 < δ) :
    Small fun h => ∀ u, g.BoundedLayer A B h u → ¬ g.equal u (A h) →
      ∃ i : ℕ, 1 ≤ i ∧ |g.eigenvalue h u i| ≤ δ := by
  obtain ⟨a,C,ha,hC,hs⟩ := selected hg hu
  obtain ⟨r,D,hr,_,hl⟩ := Decay.localized hg hs hB
  apply small_iff.mpr
  by_contra hn
  have hf := (not_eventually.mp hn).and_eventually ((small_iff.mp hs).and (small_iff.mp hl))
  obtain ⟨H,hH,hb⟩ := frequently_iff_seq_forall.mp hf
  have sel (n) := (hb n).2.1
  have hbad (n) : ∃ u, g.BoundedLayer A B (H n) u ∧ ¬ g.equal u (A (H n)) ∧
      Miss g (H n) u δ := by
    simpa only [not_forall,exists_prop,not_exists,not_and,not_le,Miss] using (hb n).1
  choose U hU hn hm using hbad
  choose X hX ht hx using fun n => Decay.max_deficit (sel n).toPositive (hU n).1
  have he (n) := ((sel n).away (hU n).1 (hn n)).trans_eq (ht n).symm
  have loc (n) := Decay.maximum_location (sel n) (hU n) (hn n) (hX n) (hx n) hr
    ((hb n).2.2 _ (hU n) _ (hX n))
  obtain ⟨σ,y,t,_,b⟩ := centers hg (fun n => (sel n).hp) hH hX loc
  exact focus_impossible (U:=U ∘ σ) hc b ha hd hC hB (fun n => sel (σ n))
    (fun n => hU _) (fun n => he _) (fun n => hm _)

end Tangential.WindowTest
