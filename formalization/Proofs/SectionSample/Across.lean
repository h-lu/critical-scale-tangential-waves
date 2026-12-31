module
public import Proofs.SectionSample.Best

/-! Tracking a matched limit whenever every sequence of observation points has the prescribed limit. -/
@[expose] public noncomputable section
namespace Tangential.SectionSample
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open Deformation SectionJets SmoothLimit

open Wall.Blowup
variable {c : Cells} {U : ℕ → Field} {W R : Field} {N : ℕ → ℕ}

def Across (U : ℕ → Field) (W : Field) :=
  ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → Follows (U ∘ σ) W

lemma across (hl : LocalSmooth U W) : Across U W :=
  fun _ hs => follows (subseq hl hs)

lemma Across.close (h : Across U W) (hw : Continuous W) (k : ℕ) :
    ∀ᶠ n in atTop, Close (U n) W k := by
  unfold Close
  by_contra! hn
  obtain ⟨σ,hσ,ha⟩ := frequently_iff_seq_forall.mp hn
  choose x hx hb using ha
  have hk (n) : x n ∈ Metric.closedBall (0:Pt) k := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx n
  obtain ⟨p,_,a,hs,ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hk
  have hl := ((h (σ ∘ a) (hσ.comp hs.tendsto_atTop) p (x ∘ a) ht).sub
    ((hw.tendsto p).comp ht)).abs
  rw [sub_self,abs_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/((k:ℝ)+1) by positivity))).exists
  exact (hb (a n)).not_ge (le_of_lt hn)

lemma selected (hc : c.Planar) (hn : Tendsto N atTop atTop) (h : Across U W)
    (hp : Pick c W R) : LocalSmooth (fun n => axis hc (N n) (U n)) R := by
  have hu := hp.matched hc.1
  have hw : Continuous W := by
    rcases (hc.1.matched_iff _).mp hu with rfl|hw
    · exact continuous_const
    exact hw.1.1.continuous
  refine SectionJets.continuity hc (fun n => (best hc (N n) (U n)).chosen) hp (fun p => ?_)
  apply (h id tendsto_id |>.point p).congr_dist
  apply tendsto_order.mpr
  refine ⟨fun _ hx => Eventually.of_forall fun _ => hx.trans_le dist_nonneg,fun ε hε => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm⟩ := exists_nat_gt ‖p‖
  let i := max k m
  filter_upwards [h.close hw i,hn.eventually (eventually_ge_atTop i)] with n ht hi
  have he := (best hc (N n) (U n)).best i hi ⟨W,hu,ht⟩
  have hm' : ‖p‖ ≤ (i:ℝ) := hm.le.trans (Nat.cast_le.mpr (le_max_right ..))
  have hk' : (k:ℝ) ≤ i := Nat.cast_le.mpr (le_max_left ..)
  rw [Real.dist_eq]
  exact (he p hm').trans_lt ((one_div_le_one_div_of_le (by positivity)
    (add_le_add_left hk' _)).trans_lt hk)

end Tangential.SectionSample
