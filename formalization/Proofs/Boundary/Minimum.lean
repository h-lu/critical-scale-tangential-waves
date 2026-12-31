module
public import Proofs.Boundary.Definer

@[expose] public noncomputable section
namespace Tangential.Wall
open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {S : Set Pt} {u f : Field} {a : ℝ}

lemma classical_of_smooth (hu : ContDiffOn ℝ ∞ u (closure S)) : Classical S u :=
  ⟨hu.of_le (by simp),(hu.mono subset_closure).of_le (by simp)⟩

lemma classical_sub {v : Field} (hu : Classical S u) (hv : Classical S v) :
    Classical S (u-v) := ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩

lemma lap_const (c : ℝ) : lap (fun _ => c) = 0 := by
  have hx : dx (fun _ => c) = 0 := by ext; simp [dx]
  have hy : dy (fun _ => c) = 0 := by ext; simp [dy]
  simp [lap,hx,hy]

lemma Domain.strict_max (h : Domain S) (hu : Classical S u)
    (hi : ∀ x ∈ S, 0 < u x → 0 < lap u x)
    (hb : ∀ x ∈ frontier S, 0 < u x → ∃ f, Defines S x f ∧
      fderivWithin ℝ u (closure S) x (grad f x) < 0) :
    ∀ x ∈ closure S, u x ≤ 0 := by
  intro z hz
  by_contra! hp
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMaxOn ⟨z,hz⟩ hu.1.continuousOn
  have ht := hp.trans_le (hm hz)
  by_cases hx' : x ∈ S
  · have hn : closure S ∈ 𝓝 x := mem_of_superset (h.opened.mem_nhds hx') subset_closure
    exact (hi x hx' ht).not_ge (lap_nonpos (hu.1.continuousOn.continuousAt hn)
      (hm.isLocalMaxOn.isLocalMax hn))
  obtain ⟨f,hf,hg⟩ := hb x ⟨hx,fun hi => hx' (interior_subset hi)⟩ ht
  have he := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hu.1.differentiableOn (by simp) _ hx).hasFDerivWithinAt (cone hf (defining_inward hf))
  rw [map_neg,neg_nonpos] at he
  exact hg.not_ge he

lemma Domain.positive_shift (h : Domain S) (ha : 0 < a) (hf : ContDiff ℝ ∞ f) :
    ∃ c : ℝ, ∀ x ∈ closure S, 0 ≤ f x + c ∧ lap f x ≤ a * (f x + c) := by
  obtain ⟨B,hB⟩ := h.compact.exists_bound_of_continuousOn
    ((cont_lap (hf.of_le (by simp))).continuousOn)
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨C + |B|/a,fun x hx => ?_⟩
  have hh : |B|/a ≤ f x + (C + |B|/a) := by
    linarith only [(abs_le.mp (show |f x| ≤ C from hC x hx)).1]
  exact ⟨(by positivity : 0 ≤ |B|/a).trans hh,
    (le_abs_self _).trans ((hB x hx).trans ((le_abs_self _).trans
      ((div_le_iff₀' ha).mp hh)))⟩

end Tangential.Wall
