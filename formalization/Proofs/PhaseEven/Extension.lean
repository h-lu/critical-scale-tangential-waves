module
public import Proofs.PhaseEven.Equal

/-! Smooth descent from the signed radius to action with preservation of periodic parameter identities. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

structure Descent (U : Set E) (f g : ℝ × E → ℝ) : Prop where
  value : ∀ t : ℝ, 0 ≤ t → ∀ p, g (t,p) = f (√(2*t),p)
  center : ∀ p ∈ U, ContDiffAt ℝ ∞ g (0,p)
  equal : ∀ p q, (p ∈ U ↔ q ∈ U) → (∀ s, f (s,p) = f (s,q)) → ∀ t, g (t,p) = g (t,q)

theorem descent [FiniteDimensional ℝ E] (ho : IsOpen U) (h : ∀ p ∈ U, EvenAt f p) :
    ∃ g, Descent U f g := by
  classical
  obtain ⟨ζ,hζ⟩ := cutoff (by norm_num : (1/2:ℝ) < 1)
  have hc : ∀ i, ContDiffOn ℝ ∞ (coeff f i) U :=
    fun i p hp => ((h p hp).coeff_smooth i).contDiffWithinAt
  obtain ⟨ε,hs,_⟩ := realize ho hζ hc (A:=fun _ _ => True) (by simp)
  refine ⟨fun x => if x.2 ∈ U then extend f ζ ε x else lift f x,?_,?_,?_⟩
  · intro t ht p
    split
    · exact extend_pos ζ ε ht
    rfl
  · intro p hp
    refine ((h p hp).extend_smooth ho hp hs).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (ho.mem_nhds hp)] with x hx
    exact ite_eq_left hx
  intro p q hpq he t
  by_cases hp : p ∈ U
  · have hq := hpq.mp hp
    simp only [ite_eq_left hp,ite_eq_left hq]
    exact extend_eq (h p hp) (h q hq) he t
  have hq := mt hpq.mpr hp
  simp only [ite_eq_right hp,ite_eq_right hq,lift,he]

lemma Descent.positive (h : Descent U f g) (ht : 0 < t)
    (hf : ContDiffAt ℝ ∞ f (√(2*t),p)) : ContDiffAt ℝ ∞ g (t,p) := by
  have hs : ContDiffAt ℝ ∞ root (t,p) :=
    ((contDiffAt_const.mul contDiffAt_fst).sqrt (mul_pos two_pos ht).ne').prodMk contDiffAt_snd
  refine (hf.comp (t,p) (f:=root) hs).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (le_mem_nhds ht)] with y hy using h.value _ hy y.2

lemma Descent.smooth (h : Descent U f g) (ht : 0 ≤ t) (hp : p ∈ U)
    (hf : ContDiffAt ℝ ∞ f (√(2*t),p)) : ContDiffAt ℝ ∞ g (t,p) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact h.center _ hp
  exact h.positive ht hf

end Tangential.PhaseEven
