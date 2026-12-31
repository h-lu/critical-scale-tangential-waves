module
public import Proofs.NeumannGap.Fold
public import Proofs.Rank.Weight

/-! The cost, mass and weak derivative of a reflected half-line jet. -/
@[expose] public noncomputable section
namespace Tangential.NeumannGap
open Set Filter MeasureTheory Real
open scoped ContDiff Topology

open LineForm
open scoped RealInnerProductSpace

variable {u : LineJet} {f g : Line}

def lift (u : LineJet) : LineJet := (ev u.1,od u.2)

lemma integrable_ev (h : IntegrableOn f ray) : Integrable (ev f) := by
  have hp : Integrable (right f) := h.integrable_indicator measurableSet_Ioi
  exact hp.add ((Measure.measurePreserving_neg _).integrable_comp_of_integrable hp)

lemma lifted (h : LineDomain ray u) : LineDomain univ (lift u) := by
  have h₁ := (both h.1).1
  have h₂ := (both h.2.1).2
  simp only [LineDomain,lift,Measure.restrict_univ,integrableOn_univ,subset_univ,true_implies]
  refine ⟨h₁,h₂,(integrable_ev h.2.2.1).congr ?_,fun φ hd hc => ?_⟩
  · refine Eventually.of_forall fun t => ?_
    dsimp only
    rcases lt_trichotomy t 0 with ht|ht|ht
    · rw [← ev_neg,← ev_neg u.1,ev_pos _ (neg_pos.mpr ht),ev_pos _ (neg_pos.mpr ht),abs_neg]
    · simp [ht,ev,right,ray]
    rw [ev_pos _ ht,ev_pos _ ht]
  have hh := (weak_iff (h₁.locallyIntegrable (by norm_num)) (h₂.locallyIntegrable (by norm_num))
    ).mp (weak_fold h) ⟨φ,hd,hc⟩
  change (∫ x, deriv φ x * ev u.1 x) = -(∫ x, φ x * od u.2 x) at hh
  simp only [mul_comm (od u.2 _),mul_comm (ev u.1 _)]
  linarith only [hh]

lemma mass_lift (h : LineDomain ray u) : lineMass univ (lift u) = 2 * lineMass ray u := by
  have hw := Rank.weighted (lifted h)
  rw [lineMass,Measure.restrict_univ,Rank.even_integral hw.sq (by intro t; simp [lift,ev_neg])]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => by simp only [lift,ev_pos _ (mem_Ioi.mp ht)]))

lemma cost_lift (hf : ∀ t, f (-t) = f t)
    (hi : Integrable (fun t => f t * (ev u.1 t)^2)) (h : LineDomain ray u) :
    lineQ univ f (lift u) = 2 * lineQ ray f u := by
  have hw := Rank.weighted (lifted h)
  have hh : Integrable (fun t => (od u.2 t)^2 + f t * (ev u.1 t)^2) := hw.dsq.add hi
  simp only [lineQ,lift,Measure.restrict_univ]
  rw [Rank.even_integral hh (by intro t; simp [hf,ev_neg,od_neg])]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => by rw [ev_pos _ (mem_Ioi.mp ht),od_pos _ (mem_Ioi.mp ht)]))

lemma pair_lift (hg : ∀ t, g (-t) = g t) (hi : MemLp g 2) (h : LineDomain ray u) :
    (∫ t, g t * ev u.1 t) = 2 * ∫ t in ray, g t * u.1 t := by
  have hh : Integrable (fun t => g t * ev u.1 t) := hi.integrable_mul (both h.1).1
  rw [Rank.even_integral hh (by intro t; simp [hg,ev_neg])]
  exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi
    (fun t ht => by rw [ev_pos _ (mem_Ioi.mp ht)]))

end Tangential.NeumannGap

