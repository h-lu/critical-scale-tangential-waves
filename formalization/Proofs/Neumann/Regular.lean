module
public import Proofs.Neumann.Test

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u r s t F : Field} {v : graph S} {f : H S}

lemma poly_cont (hr : ContinuousOn r S) (hs : ContinuousOn s S)
    (ht : ContinuousOn t S) (hu : ContinuousOn u S) :
    ContinuousOn (poly r s t u) S :=
  (hr.add (hs.mul hu)).add (ht.mul (hu.mul hu))

lemma rep_jet (hs : IsOpen S) (hu : ContDiffOn ℝ 1 u S) (hi : ⇑(J S v) =ᵐ[μ S] u) :
    Rep v (jet u) :=
  let hh := ae_grad hs (represents v).form.1 hu hi
  ⟨hi,hh.1,hh.2⟩

/-- Polynomial Neumann equations on arbitrary smooth bounded domains. The
test class is the full R2 form domain and the conclusion includes every
defining function at the boundary. -/
theorem Domain.regular (h : Domain S) (he : Poisson v f)
    (hr : ContDiffOn ℝ ∞ r (closure S)) (hs : ContDiffOn ℝ ∞ s (closure S))
    (ht : ContDiffOn ℝ ∞ t (closure S))
    (hf : ⇑f =ᵐ[μ S] poly r s t (J S v)) :
    ∃ u : Field, Rep v (jet u) ∧ ContDiffOn ℝ ∞ u (closure S) ∧ Neumann S u ∧
      ∀ p ∈ S, -lap u p = poly r s t u p := by
  obtain ⟨u,hu,hi⟩ := h.continuous he
  have hb := (represents v).form
  have hw := (poisson_iff (represents v) EventuallyEq.rfl).mp he
  obtain ⟨hs',hn⟩ := h.smooth_neumann hb (Lp.memLp f) hw
    (show Polynomial S (rep v) f r s t from ⟨hr,hs,ht,hf⟩) hu hi
  have hu' := hs'.mono (show S ⊆ closure S from subset_closure)
  exact ⟨u,rep_jet h.opened (hu'.of_le (by simp)) hi,hs',hn,
    interior h.opened hb.1 hw hu' hi
      ((poly_cont hr.continuousOn hs.continuousOn ht.continuousOn hu).mono subset_closure)
      (hf.trans (poly_congr r s t hi))⟩

lemma Domain.linear (h : Domain S) (he : Poisson v f)
    (hr : ContDiffOn ℝ ∞ r (closure S)) (hs : ContDiffOn ℝ ∞ s (closure S))
    (hf : ⇑f =ᵐ[μ S] r + s*⇑(J S v)) :
    ∃ u : Field, Rep v (jet u) ∧ ContDiffOn ℝ ∞ u (closure S) ∧ Neumann S u ∧
      ∀ p ∈ S, -lap u p = r p + s p * u p := by
  have hp : ⇑f =ᵐ[μ S] poly r s 0 (J S v) := by simpa [poly] using hf
  simpa [poly] using h.regular he hr hs (t:=0) contDiffOn_const hp

lemma Domain.inverse_smooth (h : Domain S) (hr : ContDiffOn ℝ ∞ r (closure S))
    (hf : ⇑f =ᵐ[μ S] r) :
    ∃ u : Field, Rep (inverse S f) (jet u) ∧ ContDiffOn ℝ ∞ u (closure S) ∧ Neumann S u ∧
      ∀ p ∈ S, -lap u p + u p = r p := by
  have he : ⇑(f - J S (inverse S f)) =ᵐ[μ S] r + (-1:Field) * ⇑(J S (inverse S f)) := by
    rw [neg_one_mul,← sub_eq_add_neg]
    exact (Lp.coeFn_sub ..).trans (hf.sub EventuallyEq.rfl)
  obtain ⟨u,hu,hs,hn,hp⟩ := h.linear (inverse_poisson f) hr (s:=-1) (contDiffOn_const.neg) he
  refine ⟨u,hu,hs,hn,fun p hm => ?_⟩
  simp only [hp p hm,Pi.neg_apply,Pi.one_apply,neg_one_mul,add_assoc,neg_add_cancel,add_zero]

end Tangential.Wall
