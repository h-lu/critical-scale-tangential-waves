module
public import Proofs.PhaseEven.Subtract

/-! Identical signed-radius data give identical extensions, including for negative actions. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

variable {q : E}

def Same (f g : ℝ × E → ℝ) (p q : E) :=
  ∀ᶠ t : ℝ in 𝓝 0, f (t,p) = g (t,q)

lemma same_quotient (hf : ContDiffAt ℝ ∞ f (0,p)) (hg : ContDiffAt ℝ ∞ g (0,q))
    (he : Same f g p q) : Same (quotient f) (quotient g) p q := by
  have ht : (fun t => f (t,p)) =ᶠ[𝓝 0] (fun t => g (t,q)) := he
  filter_upwards [ht] with t h
  by_cases h0 : t = 0
  · subst t
    rw [quotient,quotient,ite_eq_left rfl,ite_eq_left rfl]
    exact (partial_deriv (hf.differentiableAt (by simp))).unique
      ((partial_deriv (hg.differentiableAt (by simp))).congr_of_eventuallyEq ht)
  simp only [quotient,ite_eq_right h0,h,ht.eq_of_nhds]

lemma same_coeff (hf : EvenAt f p) (hg : EvenAt g q) (he : Same f g p q) (i : ℕ) :
    coeff f i p = coeff g i q := by
  suffices Same (advance^[i] f) (advance^[i] g) p q from this.self_of_nhds
  induction i with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have ha := (hf.iter n).smooth
    have hb := (hg.iter n).smooth
    unfold Same
    filter_upwards [same_quotient (smooth ha) (smooth hb) (same_quotient ha hb ih)] with t ht
    simp only [advance,ht]

lemma extend_eq {ζ : Line} {ε : ℕ → ℝ} (hf : EvenAt f p) (hg : EvenAt g q)
    (he : ∀ t, f (t,p) = g (t,q)) (s : ℝ) :
    extend f ζ ε (s,p) = extend g ζ ε (s,q) := by
  have hh (t : ℝ) : tail ζ ε (coeff f) 0 (t,p) = tail ζ ε (coeff g) 0 (t,q) := by
    apply tsum_congr
    intro i
    simp only [term,ite_eq_left (Nat.zero_le _),atom,
      same_coeff hf hg (Eventually.of_forall he)]
  simp only [extend,lift,remainder,sq,he,hh]

end Tangential.PhaseEven
