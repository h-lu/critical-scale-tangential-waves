module
public import Proofs.Iteration.Order

@[expose] public noncomputable section
namespace Tangential.Wall.Iteration
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {a : ℝ} {u v : Field} (ha : 1 ≤ a) (d : Domain S)

lemma preserve_lower (hu : Classical S u) (hb : Lower S u) (r : Space S)
    (hr : ∀ x : closure S, x.val ∈ S → -lap u x + a*u x ≤ r x) :
    restrict hu.1.continuousOn ≤ solve ha d r := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp d.compact
  intro x
  have ht (q : Space S) : u x ≤ solve ha d q x + ‖r-q‖/a := by
    refine closed_smooth (P:=fun q => u x ≤ solve ha d q x + ‖r-q‖/a) ?_ ?_ q
    · exact isClosed_le continuous_const
        (((ContinuousMap.evalCLM ℝ x).continuous.comp (solve ha d).continuous).add
          ((continuous_const.sub continuous_id).norm.div_const _))
    intro f hf
    obtain ⟨v,hv,hn,he,hs⟩ := solve_smooth ha d hf.contDiffOn (r:=restrict
      hf.continuous.continuousOn) rfl
    rw [hs]
    apply compare d (zero_lt_one.trans_le ha) hu (classical_of_smooth hv) (hb.order hn) _ _ x.2
    intro p hp
    let z : closure S := ⟨p,subset_closure hp⟩
    rw [he p hp]
    have he' := (r-restrict (S:=S) hf.continuous.continuousOn).norm_coe_le_norm z
    exact (hr z hp).trans (by
      rw [add_comm]
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans he'))
  simpa only [sub_self,norm_zero,zero_div,add_zero] using! ht r

lemma preserve_upper (hv : Classical S v) (hb : Upper S v) (r : Space S)
    (hr : ∀ x : closure S, x.val ∈ S → r x ≤ -lap v x + a*v x) :
    solve ha d r ≤ restrict hv.1.continuousOn := by
  let : CompactSpace (↥(closure S)) := isCompact_iff_compactSpace.mp d.compact
  intro x
  have ht (q : Space S) : solve ha d q x ≤ v x + ‖q-r‖/a := by
    refine closed_smooth (P:=fun q => solve ha d q x ≤ v x + ‖q-r‖/a) ?_ ?_ q
    · exact isClosed_le ((ContinuousMap.evalCLM ℝ x).continuous.comp (solve ha d).continuous)
        (continuous_const.add ((continuous_id.sub continuous_const).norm.div_const _))
    intro f hf
    obtain ⟨u,hu,hn,he,hs⟩ := solve_smooth ha d hf.contDiffOn (r:=restrict
      hf.continuous.continuousOn) rfl
    rw [hs]
    apply compare d (zero_lt_one.trans_le ha) (classical_of_smooth hu) hv (hb.order hn) _ _ x.2
    intro p hp
    let z : closure S := ⟨p,subset_closure hp⟩
    rw [he p hp]
    have he' := (restrict (S:=S) hf.continuous.continuousOn-r).norm_coe_le_norm z
    rw [add_comm]
    exact sub_le_iff_le_add.mp ((sub_le_sub_left (hr z hp) (f p)).trans
      ((le_abs_self _).trans he'))
  simpa only [sub_self,norm_zero,zero_div,add_zero] using! ht r

end Tangential.Wall.Iteration
