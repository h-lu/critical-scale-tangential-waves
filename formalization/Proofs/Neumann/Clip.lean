module
public import Proofs.Localize.Glue

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace Flat
variable {O : Set Pt} {η b : Field}

def clip (p : Pt) : Pt := (p.1,max p.2 0)
lemma clip_cont : Continuous clip := continuous_fst.prodMk (continuous_snd.max continuous_const)
lemma clip_mem (p : Pt) : clip p ∈ closure D := by
  rw [closure_D];exact le_max_right p.2 0
lemma clip_id {p : Pt} (hp : p ∈ D) : clip p = p := by
  change 0 < p.2 at hp
  simp [clip,max_eq_left hp.le]

lemma off_x (a : Field) (i : ℕ) (p : Pt) (hp : p ∉ tsupport a) :
    dx^[i] a p = 0 := by
  induction i generalizing p with
  | zero => exact image_eq_zero_of_notMem_tsupport hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have he : (fun t => dx^[i] a (t,p.2)) =ᶠ[𝓝 p.1] fun _ => 0 := by
      have ht : Tendsto (fun t : ℝ => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [ht ((isClosed_tsupport a).isOpen_compl.mem_nhds hp)] with t hh
      exact ih _ hh
    exact he.deriv_eq.trans (deriv_const ..)

lemma clip_order {a : Field} (hO : IsOpen O) (ha : Horizontal O 0 a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ O) (i : ℕ) :
    ∃ A : SupField, (∀ p : Pt, A p = dx^[i] a (clip p)) ∧
      ∀ p : Pt, HasDerivAt (fun s => A (s,p.2)) (dx^[i+1] a (clip p)) p.1 := by
  have hd : ContinuousOn (dx^[i] a) (closure D) := by
    intro p hp
    by_cases hz : p ∈ tsupport a
    · exact ((ha i).1.continuousOn p ⟨hp,hs hz⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds (hs hz))))
    have he : dx^[i] a =ᶠ[𝓝 p] (fun _ => 0) :=
      ((isClosed_tsupport a).isOpen_compl.eventually_mem hz).mono fun q h => off_x a i q h
    exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt
  have hh := hd.comp_continuous clip_cont clip_mem
  obtain ⟨B,hB⟩ := (hc.isCompact.inter_right isClosed_closure).exists_bound_of_continuousOn
    (hd.mono inter_subset_right)
  have hb (p : Pt) : ‖(dx^[i] a ∘ clip) p‖ ≤ max B 0 := by
    by_cases hp : clip p ∈ tsupport a
    · exact (hB (clip p) ⟨hp,clip_mem _⟩).trans (le_max_left ..)
    rw [Function.comp_apply,off_x a i _ hp,norm_zero];exact le_max_right ..
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hh _ hb,fun _ => rfl,fun p => ?_⟩
  rw [Function.iterate_succ_apply']
  change HasDerivAt (fun s => dx^[i] a (s,(clip p).2)) _ (clip p).1
  by_cases hp : clip p ∈ tsupport a
  · exact (ha i).2.deriv ⟨clip_mem p,hs hp⟩
  have ht : Tendsto (fun t : ℝ => (t,(clip p).2)) (𝓝 (clip p).1) (𝓝 (clip p)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun s => dx^[i] a (s,(clip p).2)) =ᶠ[𝓝 (clip p).1] fun _ => 0 :=
    (ht.eventually ((isClosed_tsupport a).isOpen_compl.eventually_mem hp)).mono fun _ h =>
      off_x _ _ _ h
  rw [← Function.iterate_succ_apply' dx i a,off_x a (i+1) _ hp]
  exact (hasDerivAt_const _ _).congr_of_eventuallyEq he

lemma clip_coeff (hO : IsOpen O) (h : Cut O η) (hb : ContDiffOn ℝ ∞ b (rim O)) :
    ∃ A : SupField, ContDiff ℝ ∞ (move A) ∧ EqOn (A : Field) (η*b) D := by
  have hi : Horizontal O 0 (η*b) := horiz_of_smooth hO (h.smooth.contDiffOn.mul hb)
  choose A hA hD using clip_order hO hi h.compact.mul_right
    (tsupport_mul_subset_left.trans h.inside)
  refine ⟨A 0, smooth_move A (fun i p t => ?_) 0,fun p hp => ?_⟩
  · rw [hA]
    have hd := hD i (slide t p)
    change HasDerivAt (fun s => A i (s,p.2)) _ (p.1+t) at hd
    exact hd.comp_const_add _ _
  rw [hA,clip_id hp]
  rfl

end Flat

end Tangential.Wall
