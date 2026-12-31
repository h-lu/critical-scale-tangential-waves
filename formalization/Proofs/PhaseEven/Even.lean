module
public import Proofs.PhaseEven.Lift

/-! The even expansion in the action variable by iterated smooth division. -/
@[expose] public noncomputable section
namespace Tangential.PhaseEven
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open PhaseSeries

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {p : E} {x : ℝ × E} {f g : ℝ × E → ℝ} {t s : ℝ} {n : ℕ}

def flip (x : ℝ × E) := (-x.1,x.2)

structure EvenAt (f : ℝ × E → ℝ) (p : E) : Prop where
  smooth : ContDiffAt ℝ ∞ f (0,p)
  symm : ∀ᶠ z in 𝓝 ((0:ℝ),p), f (flip z) = f z

def advance (f : ℝ × E → ℝ) (z : ℝ × E) := 2 * quotient (quotient f) z
def coeff (f : ℝ × E → ℝ) (i : ℕ) (p : E) := advance^[i] f (0,p)
def sq (z : ℝ × E) := (z.1^2/2,z.2)

lemma even_deriv (hd : DifferentiableAt ℝ f (0,p))
    (he : ∀ᶠ t : ℝ in 𝓝 0, f (-t,p) = f (t,p)) :
    quotient f (0,p) = 0 := by
  have ht := partial_deriv hd
  have hn := (hasDerivAt_id' (0:ℝ)).neg
  have hh : HasDerivAt (fun t => f (-t,p)) (partial₁ f (0,p)*(-1)) 0 :=
    (show HasDerivAt (fun t => f (t,p)) (partial₁ f (0,p)) (-id (0:ℝ)) by simpa using ht).comp 0 hn
  have hu := ht.unique (hh.congr_of_eventuallyEq (EventuallyEq.symm he))
  rw [quotient,ite_eq_left rfl]
  linarith only [hu]

lemma EvenAt.split (h : EvenAt f p) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), f z = f (0,z.2) + (z.1^2/2) * advance f z := by
  have ho : (fun z => f (flip z)) =ᶠ[𝓝 ((0:ℝ),p)] f := h.symm
  have hc : ContinuousAt (fun z : ℝ × E => ((0:ℝ),z.2)) (0,p) := by fun_prop
  filter_upwards [hc.eventually ho.eventuallyEq_nhds,hc.eventually
    ((h.smooth.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))] with z he hd
  have ha : quotient f (0,z.2) = 0 :=
    even_deriv (hd.differentiableAt one_ne_zero)
      ((continuous_id.prodMk (continuous_const (y:=z.2))).continuousAt.eventually he)
  have h1 := div_identity f z.1 z.2
  have h2 := div_identity (quotient f) z.1 z.2
  rw [ha,sub_zero] at h2
  rw [← h2] at h1
  rw [advance]
  linarith only [h1]

lemma EvenAt.next (h : EvenAt f p) : EvenAt (advance f) p := by
  refine ⟨contDiffAt_const.mul (PhaseEven.smooth (PhaseEven.smooth h.smooth)),?_⟩
  have ht : Tendsto flip (𝓝 ((0:ℝ),p)) (𝓝 (0,p)) := by
    simpa [flip] using (show Continuous (flip (E:=E)) by unfold flip; fun_prop).tendsto ((0:ℝ),p)
  filter_upwards [h.split,ht.eventually h.split,h.symm] with z hz hv he
  rcases eq_or_ne z.1 0 with h0|hn
  · rw [show flip z = z by exact Prod.ext (by simp [flip,h0]) rfl]
  rw [he,hz] at hv
  simp only [flip,neg_sq] at hv ⊢
  exact (mul_left_cancel₀ (by positivity : z.1^2/2 ≠ 0) (add_left_cancel hv)).symm

lemma EvenAt.iter (h : EvenAt f p) (n : ℕ) : EvenAt (advance^[n] f) p := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.next

lemma EvenAt.taylor (h : EvenAt f p) (m : ℕ) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p), f z = (∑ i ∈ Finset.range m, (z.1^2/2)^i * coeff f i z.2) +
      (z.1^2/2)^m * advance^[m] f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    filter_upwards [ih,(h.iter m).split] with z hz hh
    rw [hz,hh,Finset.sum_range_succ,pow_succ,coeff,Function.iterate_succ_apply']
    ring

end Tangential.PhaseEven
