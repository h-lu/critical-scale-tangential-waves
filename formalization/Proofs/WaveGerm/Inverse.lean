module
public import Proofs.WaveGerm.Algebra
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Smooth inverse families with power growth and analytic germs at vanishing parameters. -/
@[expose] public noncomputable section
namespace Tangential.WaveGerm
open Set Filter Switching.Low
open scoped ContDiff Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {ι : Type} {s t a b r C : ℝ} {f u : ι → ℝ → E} {v : ι → ℝ → F} {i j n : ℕ}


namespace Regime
variable {d : Regime ι} {q p : Bool}


section
variable [CompleteSpace E]

lemma inverse_derivative {A : ℝ → Op E} (hA : ContDiff ℝ ∞ A)
    (hi : ∀ t, (A t).IsInvertible) (t : ℝ) :
    deriv (fun t => (A t).inverse) t =
      -((A t).inverse.comp ((deriv A t).comp (A t).inverse)) := by
  let B := fun t => (A t).inverse
  have hb : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.mpr fun s =>
    (hi s).contDiffAt_map_inverse.comp s hA.contDiffAt
  have he := ((hA.differentiable (by simp) t).hasDerivAt.mul
    (hb.differentiable (by simp) t).hasDerivAt).deriv
  have ht : A * B = fun _ => 1 := funext fun s => (hi s).self_comp_inverse
  rw [ht,deriv_const'] at he
  have hu : B t * A t = 1 := (hi t).inverse_comp_self
  change deriv B t = -(B t * (deriv A t * B t))
  have hh := congrArg (B t * ·) he
  rw [mul_zero,mul_add,← mul_assoc _ (A t),hu,one_mul] at hh
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh.symm)

lemma Jets.inverse {A : ι → ℝ → Op E} (hA : d.Jets false A)
    (hi : ∀ᶠ z in d.base, ∀ t, (A z t).IsInvertible)
    (hb : d.Rate false (fun z t => (A z t).inverse)) :
    d.Jets false (fun z t => (A z t).inverse) := by
  have hs : d.Smooth (fun z t => (A z t).inverse) := by
    filter_upwards [hA.reg,hi] with z hz hh
    exact contDiff_iff_contDiffAt.mpr fun t => (hh t).contDiffAt_map_inverse.comp t hz.contDiffAt
  intro n
  induction n with
  | zero => exact Grade.start hs hb
  | succ n ih =>
    refine Grade.step hs hb ((ih.comp ((hA.next n).comp ih)).neg.congr ?_)
    filter_upwards [hA.reg,hi] with z hz hh t
    exact (inverse_derivative hz hh t).symm

end

omit [NormedSpace ℝ E] in
lemma Vanish.eventually (hf : d.Vanish f) {P : E → Prop} (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ z in d.base, ∀ t, P (f z t) := hf _ hp

lemma Grade.analytic {g : E → F} [CompleteSpace F] (hf : d.Grade false n f)
    (hv : d.Vanish f) (hg : AnalyticAt ℝ g 0) :
    d.Grade false n (fun z t => g (f z t)) := by
  have hb {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : E → F} (hg : AnalyticAt ℝ g 0) : d.Rate false (fun z t => g (f z t)) := by
    refine Rate.poly_iff.mpr ⟨0,‖g 0‖+1,by positivity,?_⟩
    have ht := hv.eventually (P:=fun x => ‖g x‖ < ‖g 0‖+1)
      (hg.continuousAt.norm.eventually (gt_mem_nhds (by linarith)))
    exact ht.mono fun z hz t => by rw [Real.rpow_zero,mul_one]; exact (hz t).le
  have hs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : E → F} (hg : AnalyticAt ℝ g 0) : d.Smooth (fun z t => g (f z t)) := by
    filter_upwards [hf.reg,hv.eventually hg.eventually_analyticAt] with z hz hu
    exact contDiff_iff_contDiffAt.mpr fun t => (hu t).contDiffAt.comp t hz.contDiffAt
  induction n generalizing F with
  | zero => exact Grade.start (hs hg) (hb hg)
  | succ n ih =>
    have hc := ih hf.down hg.fderiv
    refine Grade.step (hs hg) (hb hg) ((hc.eval hf.next).congr ?_)
    filter_upwards [hf.reg,hv.eventually hg.eventually_analyticAt] with z hz hu t
    exact (((hu t).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hz.differentiable (by simp) t).hasDerivAt).deriv).symm

lemma Jets.analytic {g : E → F} [CompleteSpace F] (hf : d.Jets true f)
    (hg : AnalyticAt ℝ g 0) : d.Jets false (fun z t => g (f z t)) :=
  fun n => (hf.poly n).analytic hf.vanish hg

end Regime

end Tangential.WaveGerm
