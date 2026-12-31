module
public import Proofs.Upper.Local

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {M : ℝ}

lemma Domain.strong_interior (d : Domain S) (hc : IsConnected S)
    (hu : ContDiffOn ℝ ∞ u (closure S)) (hM : 0 < M)
    (h₀ : ∀ p ∈ S, 0 ≤ u p) (hl : ∀ p ∈ S, lap u p ≤ M*u p) :
    EqOn u 0 (closure S) ∨ ∀ x ∈ S, 0 < u x := by
  by_cases hz : ∃ x ∈ S, u x = 0
  · left
    let Z := {p | p ∈ S ∧ u p = 0}
    have ho : IsOpen Z := by
      apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨hx,he⟩
      filter_upwards [d.opened.mem_nhds hx,rad2_interior d.opened hx] with y hy hb
      exact ⟨hy,local_hopf d hu hM h₀ hl he hb⟩
    have hs : closure Z ⊆ {p | p ∈ closure S ∧ u p = 0} :=
      closure_minimal (fun _ h => ⟨subset_closure h.1,h.2⟩)
        (isClosed_closure.isClosed_eq hu.continuousOn continuousOn_const)
    obtain ⟨x,hx,he⟩ := hz
    have ht := hc.isPreconnected.subset_of_closure_inter_subset ho
      ⟨x,hx,hx,he⟩ (fun _ h => ⟨h.2,(hs h.1).2⟩)
    exact fun _ h => (hs (closure_mono ht h)).2
  right
  exact fun x hx => (h₀ x hx).lt_of_ne fun he => hz ⟨x,hx,he.symm⟩

open Barrier
lemma gradSq_cont (hf : ContDiff ℝ ∞ f) : Continuous (gradSq f) := by
  have h : Continuous (grad f) := continuous_iff_continuousAt.mpr fun _ =>
    (grad_smooth_at hf.contDiffAt).continuousAt
  exact (h.fst.pow 2).add (h.snd.pow 2)

lemma Domain.wall_separation (d : Domain S) (hf : Sign S f)
    (hd : ∀ x ∈ frontier S, Defines S x f)
    (hu : ContinuousOn u (closure S)) (hp : ∀ x ∈ S, 0 < u x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closure S, r ≤ u x + gradSq f x := by
  apply compact_positive d.compact (hu.add (gradSq_cont hf.smooth).continuousOn)
  intro x hx
  by_cases hs : x ∈ S
  · exact add_pos_of_pos_of_nonneg (hp _ hs) (by unfold gradSq; positivity)
  have ht : x ∈ frontier S := ⟨hx,fun he => hs (interior_subset he)⟩
  have hcl := isClosed_closure.isClosed_le (continuousOn_const (c:=(0:ℝ))) hu
  have hw : closure S ⊆ {y | y ∈ closure S ∧ 0 ≤ u y} :=
    closure_minimal (fun _ h => ⟨subset_closure h,(hp _ h).le⟩) hcl
  exact add_pos_of_nonneg_of_pos (hw hx).2 (by rw [gradSq_mag];exact sq_pos_of_pos (hd _ ht).2.1)

end Tangential.Wall
